"""Release-interface constraints, reusable with or without a measured EIF."""
def select_supervision(profile, service, item, lifecycle, lifecycle_sha, proof_sha):
    if (item['schema'] != 'nitro-bootstrap-supervision-v1'
            or item['parents_sha256'] != {'proof/machine/lifecycle/receipt.json': lifecycle_sha}
            or item['service_sha256'] != lifecycle['elf_sha256']
            or profile not in item['service_sha256'] or item['service_sha256'][profile] != service):
        raise ValueError('bootstrap PID1 supervision requires the selected service/profile')
    image = item['init']
    scope = item['scope']
    if (image['sha256'] != 'c478b57a645ec594df9c355824f571bb684ca559d35ab380bb0cda81a0dc590d'
            or image['git_blob'] != '4825177283ee249df32fc07e129805380fe62a64'
            or image['upstream_commit'] != '536dca352e130e23bb39b6227753c91ad702048d'
            or image['bytes'] != 738616 or scope['ordinary_cmd'] != '/service'
            or scope['max_pid1_fork_calls'] != 1 or scope['max_clone_per_ordinary_libc_fork'] != 1
            or scope['wait_any_child'] is not True or scope['waits_for_original_pid'] is not True
            or scope['negative_wait_is_fatal'] is not True or scope['reboot_command'] != 0x01234567
            or scope['reboot_return_main_status'] != 0 or scope['kernel_restart_outcome'] is not None
            or scope['physical_disposal'] is not None or scope['measurement_performed_by_article'] is not False
            or item['cuts']['matched_status_all_returning_arms_reach'] != '0x410718'):
        raise ValueError('bootstrap PID1 supervision changes the artifact, restart request or disposal scope')
    return {'proof_sha256': proof_sha, 'init_sha256': image['sha256'],
            'max_pid1_fork_calls': scope['max_pid1_fork_calls'],
            'waits_for_original_pid': True, 'linux_reboot_command': scope['reboot_command'],
            'returned_reboot_main_status': 0, 'requires_matching_measured_init': True,
            'kernel_restart_outcome': None, 'physical_disposal': None}
