"""A precommitted public-cohort lottery. The dispatcher has no endpoint or game oracle."""
from fractions import Fraction
from secrets import randbelow


def bucket_for(rule, observed_request):
    if observed_request is not None and type(observed_request) is not str:
        raise ValueError('public cut must be null or a request ciphertext token')
    buckets = [b for b in rule if b['game_view'] == observed_request]
    if len(buckets) != 1:
        raise ValueError('unknown or ambiguous public prefix')
    return buckets[0]


def decide(rule, observed_request, ticket):
    """Map a fresh uniform ticket to the selected native public cohort."""
    bucket = bucket_for(rule, observed_request)
    if type(ticket) is not int:
        raise ValueError('ticket must be an integer')
    if not 0 <= ticket < bucket['tickets']:
        raise ValueError('ticket outside public lottery')
    for choice in bucket['choices']:
        if ticket < choice['tickets']:
            return choice['native_view']
        ticket -= choice['tickets']
    raise ValueError('incomplete public lottery')


def sample(rule, observed_request, draw=randbelow):
    """Use a uniform private draw independent of both endpoint completions."""
    n = bucket_for(rule, observed_request)['tickets']
    return decide(rule, observed_request, draw(n))


def make_rule(x, native_views, game_views):
    return [{'game_view': view, 'tickets': sum(row[j] for row in x),
             'choices': [{'native_view': native_views[i], 'tickets': row[j]}
                         for i,row in enumerate(x) if row[j]]}
            for j,view in enumerate(game_views)]


def transportation(supply, demand, reward):
    """Maximize reward with exact successive shortest augmenting paths."""
    n, m = len(supply), len(demand)
    x = [[0]*m for _ in supply]
    left, right = supply.copy(), demand.copy()
    size = n+m
    while any(left):
        # Forward edges can always carry more flow. Reversing a previous
        # assignment subtracts exactly its reward. There are no improving cycles
        # after a maximum-reward augmentation.
        dist = [Fraction(0) if i<n and left[i] else None for i in range(size)]
        previous = [None]*size
        for _ in range(size-1):
            changed = False
            for i in range(n):
                for j in range(m):
                    c = n+j
                    if dist[i] is not None and (dist[c] is None or dist[c] < dist[i]+reward[i][j]):
                        dist[c],previous[c],changed = dist[i]+reward[i][j],i,True
                    if x[i][j] and dist[c] is not None and (dist[i] is None or dist[i] < dist[c]-reward[i][j]):
                        dist[i],previous[i],changed = dist[c]-reward[i][j],c,True
            if not changed:
                break
        end = max((n+j for j in range(m) if right[j]), key=lambda c:dist[c])
        path = [end]
        while previous[path[-1]] is not None:
            prev = previous[path[-1]]
            if prev in path:
                raise ValueError('cyclic augmenting path')
            path.append(prev)
        path.reverse()
        amount = min(left[path[0]],right[end-n])
        for u,v in zip(path,path[1:]):
            if u>=n:
                amount = min(amount,x[v][u-n])
        if amount<=0:
            raise ValueError('invalid augmentation')
        for u,v in zip(path,path[1:]):
            if u<n:
                x[u][v-n] += amount
            else:
                x[v][u-n] -= amount
        left[path[0]] -= amount
        right[end-n] -= amount

    # Potentials on the residual graph give an independently checkable dual.
    p = [Fraction(0)]*size
    for _ in range(size):
        changed = False
        for i in range(n):
            for j in range(m):
                c=n+j
                if p[c]<p[i]+reward[i][j]:
                    p[c],changed=p[i]+reward[i][j],True
                if x[i][j] and p[i]<p[c]-reward[i][j]:
                    p[i],changed=p[c]-reward[i][j],True
        if not changed:
            break
    offset=max(p[:n])
    return x, [offset-v for v in p[:n]], [v-offset for v in p[n:]]

if __name__ == '__main__':
    import argparse
    import json
    from pathlib import Path
    cli = argparse.ArgumentParser(description='Choose a cohort from a frozen public rule.')
    cli.add_argument('rule', type=Path)
    cli.add_argument('observed_json', help='JSON null or the previously observed ciphertext token')
    cli.add_argument('--ticket', type=int, help='replay a particular uniform ticket')
    args = cli.parse_args()
    try:
        rule = json.loads(args.rule.read_bytes())
        view = json.loads(args.observed_json)
        chosen = sample(rule, view) if args.ticket is None else decide(rule, view, args.ticket)
    except (OSError, ValueError, KeyError, TypeError) as e:
        cli.exit(1, str(e)+'\n')
    print(json.dumps(chosen))
