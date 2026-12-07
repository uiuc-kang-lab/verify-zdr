import copy
import unittest

import reference_shared_catalog as catalog


def entry(slug, digit, field):
    return {'receipt': f'proof/{slug}/evidence.json', 'sha256': digit * 64, 'selected_field': field}


def select(*entries):
    selected = {'evidence_sha256': {}}
    for row in entries:
        selected['evidence_sha256'][row['receipt']] = row['sha256']
        parent = selected
        for component in row['selected_field'].split('.'):
            parent = parent.setdefault(component, {})
        parent['proof_sha256'] = row['sha256']
    return selected


class SharedCatalogTests(unittest.TestCase):
    def setUp(self):
        self.a = entry('alpha-proof', 'a', 'worker.first')
        self.b = entry('beta-proof', 'b', 'session.second')
        self.profiles = {name:select(self.a, self.b) for name in ('original','framed')}

    def test_human_alias_and_nonstandard_shape_survive_completion(self):
        legacy = {'receipt':'proof/nested/special.json','sha256':{'piece':'c'*64},'selected_field':'legacy.group'}
        old = {'hand_written_title':self.a, 'beta_proof':legacy}
        before = copy.deepcopy(old)
        new = catalog.complete_shared_catalog(old, self.profiles)
        self.assertEqual(old, before)
        self.assertEqual(new, {**old, 'beta_proof_2':self.b})
        self.assertEqual(new, catalog.complete_shared_catalog(new,self.profiles))
        self.assertEqual([], catalog.missing_shared_entries(new,self.profiles))
        catalog.validate({'another_name':self.a, 'any_other_label':self.b},self.profiles)

    def test_generator_preserves_both_receipts_when_default_names_collide(self):
        c = entry('alpha_proof','c','third')
        profiles = {'framed':select(self.a,c), 'original':select(c,self.a)}
        self.assertEqual(catalog.complete_shared_catalog({},profiles),
                         {'alpha_proof':self.a,'alpha_proof_2':c})
        self.assertEqual(list(catalog.complete_shared_catalog({}, dict(reversed(profiles.items())))),
                         ['alpha_proof','alpha_proof_2'])

    def test_omissions_and_field_or_receipt_swaps_do_not_cover_shared_triples(self):
        complete={'alpha':self.a, 'beta':self.b}
        for key in ('selected_field','sha256','receipt'):
            changed=copy.deepcopy(complete)
            changed['alpha'][key],changed['beta'][key]=changed['beta'][key],changed['alpha'][key]
            with self.subTest(key=key), self.assertRaisesRegex(ValueError,'2 missing'):
                catalog.validate(changed,self.profiles)
        with self.assertRaisesRegex(ValueError,r'proof/alpha-proof/evidence.json at worker.first'):
            catalog.validate({'beta':self.b},self.profiles)

    def test_only_an_identical_unambiguous_pair_is_required(self):
        framed=self.profiles['framed']
        mutations = [
            lambda p: p.pop('worker'),
            lambda p: p['evidence_sha256'].pop(self.a['receipt']),
            lambda p: p.setdefault('same_digest_elsewhere',p['worker']['first']),
            lambda p: p['evidence_sha256'].update({'proof/other/evidence.json':self.a['sha256']}),
            lambda p: p.update({'moved':p.pop('worker')}),
        ]
        for mutate in mutations:
            pair={'original':self.profiles['original'], 'framed':copy.deepcopy(framed)}
            mutate(pair['framed'])
            self.assertEqual(catalog.complete_shared_catalog({},pair), {'beta_proof':self.b})
        different=entry('alpha-proof', 'c', 'worker.first')
        self.assertEqual(catalog.complete_shared_catalog({}, {'original':self.profiles['original'],
                         'framed':select(self.b,different)}),{'beta_proof':self.b})
        other_path=entry('other-path','a','worker.first')
        self.assertEqual(catalog.complete_shared_catalog({}, {'original':self.profiles['original'],
                         'framed':select(self.b,other_path)}),{'beta_proof':self.b})

    def test_other_shapes_do_not_become_auto_named(self):
        p={'evidence_sha256':{}, 'group':{}}
        for i, name in enumerate(('contains.dot', 'raw/slash', 'tilde~', 'list', 'dict_digest', '')):
            digest = f'{i:064x}'
            p['evidence_sha256'][f'proof/item-{i}/evidence.json'] = digest
            obj={'proof_sha256':digest}
            if name=='list':
                obj=[obj]
            elif name=='dict_digest':
                obj={'proof_sha256':{'nested':digest}}
            p['group'][name]=obj
        p['top']={'proof_sha256':'a'*64}
        p['evidence_sha256']['proof/nested/dir/evidence.json']='a'*64
        p['evidence_sha256']['proof/other/resource_evidence.json']='a'*64
        self.assertEqual(catalog.profile_entries(p),set())
        with self.assertRaisesRegex(ValueError,'both release profiles'):
            catalog.complete_shared_catalog({}, {'original':p})
