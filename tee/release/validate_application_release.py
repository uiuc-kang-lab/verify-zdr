#!/usr/bin/env python3
"""Match an operator-signed release to the selected ARM64 application and client proofs."""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import inspect
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import eif_measurements
import eif_payloads
import gate
import header_calibration
import packaged_policy

EIF_BOOTSTRAP_IDENTITY = 'proof/eif-bootstrap-identity/evidence.json'
EIF_MEASUREMENT_STREAM = 'proof/eif-measurement-stream/evidence.json'
WORKER_CANCELLATION = 'proof/worker-cancellation/evidence.json'
COMPLETED_CPU_EPOCH_INVALIDATION = 'proof/completed-cpu-epoch-invalidation/evidence.json'
STOPPED_ENCLAVE_EPOCH_CUSTODY = 'proof/stopped-enclave-epoch-custody/evidence.json'
RETIRED_BYTE_CUSTODY = 'proof/retired-byte-custody/evidence.json'
RETIRED_INTERVAL_COVERAGE = 'proof/retired-interval-coverage/evidence.json'
GUEST_WORKER_REUSED_FRAME_CLEAR = 'proof/guest-worker-reused-frame-clear/evidence.json'
CANCELLED_WORKER_RETURN_WORD = 'proof/cancelled-worker-return-word/evidence.json'
INTERLEAVED_EPOCH_CUSTODY = 'proof/interleaved-epoch-custody/evidence.json'
RETIRED_EPOCH_HANDOFF = 'proof/retired-epoch-handoff/evidence.json'
GUEST_WORKER_PAGE_RELEASE = 'proof/guest-worker-page-release/evidence.json'
GUEST_WORKER_ANONYMOUS_PTE = 'proof/guest-worker-anonymous-pte/evidence.json'
RETIRED_FRAME_TRANSLATIONS = 'proof/retired-frame-translations/evidence.json'
GUEST_WORKER_CONTEXT_SWITCH = 'proof/guest-worker-context-switch/evidence.json'
GUEST_WORKER_PRESENT_PTE = 'proof/guest-worker-present-pte/evidence.json'
GUEST_VSOCK_DEQUEUE = 'proof/guest-vsock-dequeue/evidence.json'
GUEST_WORKER_EXIT_MM = 'proof/guest-worker-exit-mm/evidence.json'
CANCELLED_WORKER_LIFETIME = 'proof/cancelled-worker-lifetime/evidence.json'
WORKER_LIFETIME_CONTINUATION = 'proof/worker-lifetime-continuation/evidence.json'
DECODER_RETURN_LIFETIME = 'proof/decoder-return-lifetime/evidence.json'
RETIRED_DECODER_RESPONSE_WRITE = 'proof/retired-decoder-response-write/evidence.json'
RETIRED_DECODER_BOUNDARY = 'proof/retired-decoder-boundary/evidence.json'
WORKER_TEARDOWN = 'proof/application-lifetime-refinement/evidence.json'
ACCEPTED_SOCKET = 'proof/model-decoder/accepted-socket-evidence.json'
RESPONSE_FRAME = 'proof/model-decoder/response-frame-evidence.json'
NSM_RESPONSE = 'proof/nsm-issuer/response-evidence.json'
NSM_INTERVAL = 'proof/nsm-issuer/response-interval-evidence.json'
CLIENT_APPROVAL = 'proof/client-approval/evidence.json'
CLIENT_OPEN = 'proof/model-decoder/client-open-evidence.json'
NSM_RETURNED_RESPONSE = 'proof/nsm-returned-response/evidence.json'
NSM_FAILED_ISSUANCE = 'proof/nsm-failed-issuance/evidence.json'
NSM_REQUEST = 'proof/nsm-issuer/request-evidence.json'
HARDEN = 'proof/native-lifecycle/hardening-evidence.json'
BOOTSTRAP_PID1 = 'proof/nitro-bootstrap-no-restart/evidence.json'
LIFECYCLE = 'proof/machine/lifecycle/receipt.json'
BOOTSTRAP = 'proof/native-lifecycle/bootstrap-evidence.json'
APPLICATION = 'proof/model-decoder/application-result-evidence.json'
OWNED_LOADER = 'proof/model-decoder/owned-loader-evidence.json'
NUMERICAL_SHA = 'proof/owned-model-sha256/evidence.json'
LOADER_SHA = 'proof/owned-model-sha256/loader-release-evidence.json'
CLIENT_RECEIPT = 'proof/model-decoder/application-receipt-evidence.json'
FINISHED = 'proof/model-decoder/finished-channel-evidence.json'
TRANSPORT = 'proof/model-decoder/transport-seal-evidence.json'
TRANSPORT_OPEN = 'proof/model-decoder/transport-open-evidence.json'
OPEN32 = 'proof/model-decoder/transport-open32-evidence.json'
OPEN_LENGTH = 'proof/model-decoder/transport-open-length-evidence.json'
OPEN_VERDICT = 'proof/model-decoder/transport-open-verdict-evidence.json'
PUBLIC_OPEN = 'proof/model-decoder/transport-public-open-evidence.json'
COMPLETE_OPEN = 'proof/model-decoder/transport-open-complete-evidence.json'
RESPONDER_OWNER = 'proof/model-decoder/responder-owner-evidence.json'
FRAMED_OWNER = 'proof/model-decoder/framed-responder-owner-evidence.json'
OFFER_WIRE = 'proof/offer-wire/evidence.json'
PARTIAL_OFFER = 'proof/offer-wire/offer_prefix_observation_evidence.json'
HISTORICAL_OFFER = 'proof/offer-qualification/evidence.json'
POLICY_WIRE = 'proof/release-policy-wire/evidence.json'
OFFER_POLICY_FIELDS = 'proof/offer-policy-fields/evidence.json'
PACKAGED_OFFER = 'proof/packaged-offer/evidence.json'
MONITORED_SESSION_OWNER = 'proof/monitored-session-owner/evidence.json'
DUPLEX_RESPONSE = 'proof/duplex-application-response/evidence.json'
MONITORED_CLIENT_SESSION = 'proof/monitored-client-session/evidence.json'
OWNED_DUPLEX_SESSION = 'proof/owned-duplex-session/evidence.json'
SOURCE_TRANSPORT_HANDOFF = 'proof/noise-packets/source_transport_handoff_evidence.json'
DUPLEX_TRAFFIC_KEYS = 'proof/duplex-traffic-keys/evidence.json'
OWNED_NOISE_EXCHANGE = 'proof/owned-noise-exchange/evidence.json'
MULTIPLEXED_RELAY = 'proof/multiplexed-session-relay/evidence.json'
RECEIPT_INTERRUPTION_REPLAY = 'proof/receipt-interruption-replay/evidence.json'
INTERRUPTED_SERVICE_RESPONSE = 'proof/interrupted-service-response/evidence.json'
INTERRUPTED_CLIENT_EXCHANGE = 'proof/interrupted-client-exchange/evidence.json'
RELAYED_HANDLER_OUTPUT = 'proof/relayed-handler-output/evidence.json'
PACKET_AUTH_COST = 'proof/packet-authentication-cost/evidence.json'
CAUSAL_RECORD_AUTH = 'proof/causal-record-authentication/evidence.json'
ACTIVE_RECORD_EXCHANGE = 'proof/active-record-exchange/evidence.json'
PACKET_AUTH_ORIGIN = 'proof/packet-authentication-origin/evidence.json'
APPLICATION_AUTH_BOUND = 'proof/application-authentication-bound/evidence.json'
SOURCE_RECORD_INTEGRITY = 'proof/source-record-integrity/evidence.json'
NATIVE_PACKET_EVENTS = 'proof/native-packet-events/evidence.json'
NATIVE_CLIENT_RECORD_SITES = 'proof/native-client-record-sites/evidence.json'
PACKET_SCHEDULER_RESOURCES = 'proof/packet-schedule-resources/evidence.json'
SERVICE_REQUEST_OPEN_PREFIX = 'proof/service-request-open-prefix/evidence.json'
AUTHENTICATION_COVERAGE = 'proof/application-authentication-coverage/evidence.json'
NATIVE_CLIENT_PROVIDER_PREFIXES = 'proof/client-provider-prefixes/evidence.json'
PAUSED_NATIVE_CLIENT = 'proof/paused-native-client/evidence.json'
NATIVE_SERVICE_RECORD_SITES = 'proof/native-service-record-sites/evidence.json'
OPTIMAL_AUTHENTICATION_COVERAGE = 'proof/optimal-authentication-coverage/evidence.json'
PENDING_PACKET_ACTIVATIONS = 'proof/pending-packet-activations/evidence.json'
CLIENT_ACCESS_MONITOR = 'proof/client-access-monitor/evidence.json'
ONLINE_AUTHENTICATION_COVERAGE = 'proof/online-authentication-coverage/evidence.json'
TWO_CLIENT_ACCESS_OBSERVATION = 'proof/two-client-access-observation/evidence.json'
MULTIROUND_AUTHENTICATION_COVERAGE = 'proof/multiround-authentication-coverage/evidence.json'
NATIVE_OVERLAP_PROJECTION = 'proof/native-overlap-projection/evidence.json'
OVERLAPPING_PACKET_ARBITER = 'proof/overlapping-packet-arbiter/evidence.json'
BLOCKED_CLIENT_CONTINUATIONS = 'proof/blocked-client-continuations/evidence.json'
CLIENT_BODY_STOP_OBSERVER = 'proof/client-body-stop-observer/evidence.json'
BLOCKED_CLIENT_PACKET_REPLAY = 'proof/blocked-client-packet-replay/evidence.json'
QUEUED_NATIVE_ACCESS = 'proof/queued-native-access/evidence.json'
STREAMING_FIFO_SCHEDULER = 'proof/streaming-fifo-scheduler/evidence.json'
QUEUED_AUTHENTICATION_VERDICT = 'proof/queued-authentication-verdict/evidence.json'
READY_POLICY_COST = 'proof/ready-policy-cost/evidence.json'
READY_DELIVERY_SCHEDULER = 'proof/ready-delivery-scheduler/evidence.json'
NATIVE_PARTIAL_HANDSHAKE_STOP = 'proof/native-partial-handshake-stop/evidence.json'
PARTIAL_SESSION_CANCELLATION = 'proof/partial-session-cancellation/evidence.json'
SNOW_LAST_RESPONSE_BYTE = 'proof/snow-last-response-byte/evidence.json'
NATIVE_LAST_RESPONSE_BYTE = 'proof/native-last-response-byte/evidence.json'
FINAL_BYTE_CHOICE_COUPLING = 'proof/final-byte-choice-coupling/evidence.json'
APPLICATION_PREFIX_COUPLING = 'proof/application-prefix-coupling/evidence.json'
FINAL_BYTE_PREFIX_CREDIT = 'proof/final-byte-prefix-credit/evidence.json'
PAIRED_SOCKET_PREFIX_PROJECTION = 'proof/paired-socket-prefix-projection/evidence.json'
BRANCHING_PREFIX_RESERVATION = 'proof/branching-prefix-reservation/evidence.json'
PAIRED_RECEIPT_POLICY_LAW = 'proof/paired-receipt-policy-law/evidence.json'
ONLINE_APPLICATION_PREFIX_DRIVER = 'proof/online-application-prefix-driver/evidence.json'
NATIVE_CONDITIONED_PREFIX = 'proof/native-conditioned-prefix/evidence.json'
DIRECTED_SESSION_WIRE = 'proof/directed-session-wire/evidence.json'
OBSERVED_FULL_BYTE_DRIVER = 'proof/observed-full-byte-driver/evidence.json'
COMMITTED_TCP_READER = 'proof/committed-tcp-reader/evidence.json'
STOPPED_NATIVE_FRAGMENT_DRIVER = 'proof/stopped-native-fragment-driver/evidence.json'
STOPPED_COMMITTED_READER = 'proof/stopped-committed-reader/evidence.json'
BOUNDED_COMMITTED_READER = 'proof/bounded-committed-reader/evidence.json'
STOPPED_READER_SCHEDULE_LOSS = 'proof/stopped-reader-schedule-loss/evidence.json'
TOTAL_PUBLIC_RANK = 'proof/total-public-rank/evidence.json'
STOPPED_RING_SCHEDULE = 'proof/stopped-ring-schedule/evidence.json'
GENERATED_RESPONDER_COMMIT = 'proof/generated-responder-commit/evidence.json'
TOTAL_RESPONDER_ENROLLMENT = 'proof/total-responder-enrollment/evidence.json'
RECEIVED_BYTE_RECEIPT_BUDGET = 'proof/received-byte-receipt-budget/evidence.json'
METERED_RECEIPT_BANK = 'proof/metered-receipt-bank/evidence.json'
PUBLIC_RESPONSE_RECEIPT = 'proof/public-response-receipt/evidence.json'
IDEAL_RESPONDER_ORIGIN = 'proof/ideal-responder-origin/evidence.json'
JOINT_APPROVAL_GAME = 'proof/joint-approval-game/evidence.json'
FIXED_ROUTE_APPROVAL_FRONTIER = 'proof/fixed-route-approval-frontier/evidence.json'
FIXED_ROUTE_ISSUED_SERVICE = 'proof/fixed-route-issued-service/evidence.json'
TRANSPARENT_ISSUED_SERVICE = 'proof/transparent-issued-service/evidence.json'
FORWARDED_OFFER_RECEIPT = 'proof/forwarded-offer-receipt/evidence.json'
ISSUED_RESPONDER_APPLICATION = 'proof/issued-responder-application/evidence.json'
ISSUED_RESPONDER_FLIGHT = 'proof/issued-responder-flight/evidence.json'
CAUSAL_TCP_FLIGHT = 'proof/causal-tcp-flight/evidence.json'
FEEDBACK_RESPONDER_READER = 'proof/feedback-responder-reader/evidence.json'
SINGLE_CHALLENGE_FORK = 'proof/single-challenge-fork/evidence.json'
NATIVE_REFERENCE_APPROVAL = 'proof/native-reference-approval/evidence.json'
CAUSAL_IDEAL_SUBMISSION = 'proof/causal-ideal-submission/evidence.json'
NATIVE_REQUEST_QUEUE = 'proof/native-request-queue/evidence.json'
CLIENT_APPROVAL_CLOCK = 'proof/client-approval-clock/evidence.json'
REQUEST_HEADER_SOURCE_VIEW = 'proof/request-header-source-view/evidence.json'
NATIVE_ENCODER_ACCESS = 'proof/native-encoder-access/evidence.json'
NATIVE_ATTESTATION_TIME = 'proof/native-attestation-time/evidence.json'
STOPPED_PRIVATE_RECEIPT_HEADER = 'proof/stopped-private-receipt-header/evidence.json'
ENCODER_HEADER_RESOLUTION = 'proof/encoder-header-resolution/evidence.json'
CLIENT_BUFFER_LIFETIME = 'proof/client-buffer-lifetime/evidence.json'
CAUSAL_ISSUED_APPLICATION = 'proof/causal-issued-application/evidence.json'
ISSUED_MODEL_HANDLER = 'proof/issued-model-handler/evidence.json'
NATIVE_CLIENT_BUFFER_WIPE = 'proof/native-client-buffer-wipe/evidence.json'
INTERLEAVED_ISSUED_APPLICATION = 'proof/interleaved-issued-application/evidence.json'
RETURNED_HEADER_BANK = 'proof/returned-header-bank/evidence.json'
ISSUED_HEADER_TRANSFER = 'proof/issued-header-transfer/evidence.json'
CANCELLED_CLIENT_RESPONSE_WIPE = 'proof/cancelled-client-response-wipe/evidence.json'
PUBLIC_ALLOCATION_HEADER = 'proof/public-allocation-header/evidence.json'
ISSUED_EXECUTION_HISTORY = 'proof/issued-execution-history/evidence.json'
REPEATED_HEADER_DEADLINE = 'proof/repeated-header-deadline/evidence.json'
RETURNED_PREFIX_OBSERVER = 'proof/returned-prefix-observer/evidence.json'
ATTESTED_SESSION = 'proof/attested-client-session/evidence.json'
SESSION_BUILD = 'proof/client-session-build/evidence.json'
SESSION_FRAMES = 'proof/client-session-frames/evidence.json'
CLOCK_WINDOW = 'proof/attestation-clock-window/evidence.json'
OBSERVED_CLIENT = 'proof/observed-client-native/evidence.json'
CLIENT_SECOND = 'proof/model-decoder/client-second-evidence.json'
FIRST_FLIGHT_CLIENT = 'proof/model-decoder/first_flight_client_evidence.json'
FIRST_FLIGHT_RESPONDER = 'proof/model-decoder/first_flight_responder-evidence.json'
FIRST_FLIGHT_RECV = 'proof/model-decoder/first_flight_recv_evidence.json'
FIRST_FLIGHT_VERDICT = 'proof/model-decoder/first_flight_verdict_evidence.json'
SECOND_FLIGHT_INGRESS = 'proof/model-decoder/second_flight_ingress_evidence.json'
CLIENT_APPLICATION_VERDICT = 'proof/model-decoder/client_application_verdict_evidence.json'
CLIENT_APPLICATION_SOURCE = 'proof/model-decoder/client_application_verdict_source_evidence.json'
RESPONSE_DIGEST = 'proof/model-decoder/response_digest_evidence.json'
CLIENT_RESPONSE_OPEN = 'proof/model-decoder/client_response_open_evidence.json'
CLIENT_HANDOFF = 'proof/model-decoder/client_transport_handoff_evidence.json'
SERVICE_HANDOFF = 'proof/model-decoder/service_transport_handoff_evidence.json'
CLIENT_REQUEST_SEAL = 'proof/model-decoder/client_request_seal_evidence.json'
PAIRED_PEERS = 'proof/model-decoder/interleaved_peers_evidence.json'
PAIRED_MODEL = 'proof/model-decoder/interleaved_model_answers_evidence.json'
COMMITTED_HEADER = 'proof/ideal-attestation/committed_header_writes_evidence.json'
ENROLLED_CALLBACK = 'proof/ideal-attestation/enrolled_callback_evidence.json'
ADDRESSED_CALLBACK = 'proof/ideal-attestation/addressed_callback_evidence.json'
CALLBACK_PRIVATE_LOSS = 'proof/ideal-attestation/callback_private_loss_evidence.json'
POLL_OBSERVATIONS = 'proof/noise-packets/poll_observations_evidence.json'
HEADER_ROUND = 'proof/ideal-attestation/header_round_loss_evidence.json'
HEADER_GROUPS = 'proof/ideal-attestation/header_public_groups_evidence.json'
HEADER_OVERLAP = 'proof/ideal-attestation/header_overlap_evidence.json'
ROBUST_HEADER = 'proof/ideal-attestation/header_robust_calibration_evidence.json'
JOINT_BUDGET = 'proof/ideal-attestation/joint_header_callback_bound_evidence.json'
MEASURED_APPLICATION = 'proof/ideal-attestation/measured_application_evidence.json'
MEASURED_CONTINUATION = 'proof/ideal-attestation/continuation-evidence.json'
EXPONENT_LAW = 'proof/noise-packets/packet_exponent_law_evidence.json'
INDEPENDENT_KEY = 'proof/ideal-attestation/independent_offer_key_evidence.json'
NATIVE_PAIR_COUNT = 'proof/public-key-sampling/collision-count-evidence.json'
RETAINED_DRIVER = 'proof/ideal-attestation/retained_packet_driver_evidence.json'
PUBLIC_BOOTSTRAP = 'proof/ideal-attestation/public_context_bootstrap_evidence.json'
REACHED_APPLICATION = 'proof/ideal-attestation/reached_packet_application_evidence.json'
ISSUER_ORIGIN = 'proof/ideal-attestation/issuer_offer_origin_evidence.json'
APPROVAL_GAME_MARGINALS = 'proof/approval-game-marginals/evidence.json'
APPROVAL_SIGNING_SLOTS = 'proof/approval-statement-reuse/resource_evidence.json'
APPROVAL_STATEMENT_REUSE = 'proof/approval-statement-reuse/evidence.json'
DISTINCT_APPROVAL_QUOTA = 'proof/distinct-approval-quota/evidence.json'
FRESH_RESPONDER_TICKETS = 'proof/fresh-responder-tickets/evidence.json'
FRESH_ISSUER_RESPONDER = 'proof/fresh-issuer-responder/evidence.json'
MEASURED_SERVICE_PRELUDE = 'proof/ideal-attestation/prelude-evidence.json'
FRESH_ISSUER_COVERAGE = 'proof/fresh-issuer-coverage/evidence.json'
ARCHIVE_HISTORY_BOUND = 'proof/ideal-attestation/histories-evidence.json'
APPROVAL_GAME = 'proof/ideal-attestation/evidence.json'
HASH_CARRIER = 'proof/noise-packets/packet_hash_carrier_evidence.json'
SHARED_ONLINE_APPLICATION_DRIVER = 'proof/shared-online-application-driver/evidence.json'
ENTROPY_KEY_HAZARDS = 'proof/entropy-key-hazards/evidence.json'
STOPPED_ENTROPY_APPLICATION = 'proof/stopped-entropy-application/evidence.json'
JOINT_WORKLOAD_REFINEMENT = 'proof/joint-workload-refinement/evidence.json'
RELEASE_WORKLOAD_ESTIMATE = 'proof/release-workload-estimate/evidence.json'
PACKET_ODH_EXTRACT = 'proof/packet-odh-extract/evidence.json'
HASH_COLLISION = 'proof/packet-hash-collision/evidence.json'
HKDF_PRF = 'proof/packet-hkdf-prf/evidence.json'
TRAFFIC_PRIVACY = 'proof/packet-traffic-privacy/evidence.json'
EMPTY_HANDSHAKE_PRIVACY = 'proof/packet-empty-handshake-privacy/evidence.json'
PACKET_PRIMITIVE_CERTIFICATES = 'proof/packet-primitive-certificates/evidence.json'
PACKET_EXPOSED_TESTER_WORK = 'proof/packet-exposed-tester-work/evidence.json'
PACKET_UNIFORM_SIZE_GUARD = 'proof/packet-uniform-size-guard/evidence.json'
PACKET_EXPOSED_INTEGRITY = 'proof/packet-exposed-integrity/evidence.json'
PACKET_BLIND_WORK = 'proof/packet-blind-work/evidence.json'
PACKET_BLIND_INTEGRITY = 'proof/packet-blind-integrity/evidence.json'
PACKET_RESOURCE_FRONTIER = 'proof/packet-resource-frontier/evidence.json'
ISSUER_PACKET_APPLICATION = 'proof/issuer-packet-application-bound/evidence.json'
STOPPED_ISSUER_HANDOFF = 'proof/stopped-issuer-handoff/evidence.json'
CAUSAL_ISSUER_SAMPLER = 'proof/causal-issuer-sampler/evidence.json'
ISSUANCE_COUPLING = 'proof/application-issuance-coupling/evidence.json'
ISSUANCE_REFINEMENT = 'proof/application-issuance-refinement/evidence.json'
MULTI_SETUP = 'proof/ideal-attestation/multi_context_setup_evidence.json'
SEQUENTIAL_APPLICATION = 'proof/ideal-attestation/sequential_packet_application_evidence.json'
PACKET_RUNTIME = 'proof/noise-packets/packet_runtime_envelope_evidence.json'
SEQUENTIAL_QUERY = 'proof/ideal-attestation/sequential_query_budget_evidence.json'
SEQUENTIAL_CALCULATOR = 'proof/noise-packets/sequential_packet_calculator_evidence.json'
LINUX_CLIENT_ENTROPY = 'proof/client-entropy/evidence.json'
LINUX_CLIENT_SAMPLING = 'proof/client-entropy/sampling-evidence.json'
CLIENT_EXPOSURE = 'proof/ideal-attestation/client_challenge_exposure_evidence.json'
TYPED_SETUP_REPLY = 'proof/ideal-attestation/typed_setup_reply_evidence.json'
SETUP_POPULATION = 'proof/ideal-attestation/setup_population_evidence.json'
MEASURED_OVERLAP = 'proof/ideal-attestation/measured_history_overlap_evidence.json'
APPLICATION_RISK = 'proof/noise-packets/application_risk_evidence.json'
APPLICATION_REPLAY = 'proof/ideal-attestation/application_bound_evidence.json'
REPRESENTED_SETUP = 'proof/ideal-attestation/represented_setup_evidence.json'
REPRESENTED_REPLAY = 'proof/ideal-attestation/represented_application_tables_evidence.json'
RECORDED_ACQUISITION = 'proof/ideal-attestation/recorded_setup_export_evidence.json'
PUBLIC_ACQUISITION_REPLAY = 'proof/ideal-attestation/recorded_application_replay_evidence.json'
POLICY_MIXTURE = 'proof/ideal-attestation/policy_mixture_evidence.json'
RECORDED_POLICY_MIXTURE = 'proof/ideal-attestation/recorded_policy_mixture_evidence.json'
INCREMENTAL_STOP = 'proof/ideal-attestation/incremental_stop_evidence.json'
INCREMENTAL_OBSERVER_BUDGET = 'proof/ideal-attestation/incremental_observer_budget_evidence.json'
STOP_OBSERVER_COST = 'proof/ideal-attestation/stop_observer_cost_evidence.json'
CENSORED_NATIVE_REPLAY = 'proof/ideal-attestation/censored_native_replay_evidence.json'
STOPPED_PUBLIC_OBSERVER = 'proof/ideal-attestation/stopped_public_observer_evidence.json'
OBSERVER_ENVIRONMENT = 'proof/ideal-attestation/joint_environment_evidence.json'
NATIVE_RELAY = 'proof/noise-packets/native_relay_evidence.json'
CENSORED_APPLICATION = 'proof/ideal-attestation/censored_application_evidence.json'
ATTEMPT_OBSERVER_BRIDGE = 'proof/ideal-attestation/attempt_observer_bridge_evidence.json'
ATTEMPT_EVENT_FORMAT = 'proof/ideal-attestation/attempt_event_format_evidence.json'
ATTEMPT_EVENT_APPLICATION = 'proof/ideal-attestation/attempt_event_application_evidence.json'
CLOSED_PUBLIC_APPLICATION = 'proof/ideal-attestation/closed_public_application_evidence.json'
CLOSED_PUBLIC_REPLAY = 'proof/ideal-attestation/closed_public_replay_evidence.json'
INITIAL_SEED_APPLICATION = 'proof/ideal-attestation/initial_seed_application_evidence.json'
PUBLIC_OBSERVER_PROJECTION = 'proof/ideal-attestation/public_observer_projection_evidence.json'
PACKET_CONTEXT = 'proof/noise-packets/packet_context_origin_evidence.json'
GLOBAL_PACKET = 'proof/ideal-attestation/unconditioned_packet_application_evidence.json'
CONDITIONED_PACKET = 'proof/ideal-attestation/conditioned_packet_application_evidence.json'
MIDDLE_PACKET = 'proof/ideal-attestation/middle_packet_reduction_evidence.json'
PACKET_ENVIRONMENT = 'proof/ideal-attestation/packet_environment_evidence.json'
PACKET_MATH = 'proof/ideal-attestation/packet_advantage_arithmetic_evidence.json'
PACKET_RISK = 'proof/noise-packets/packet_advantage_bound_evidence.json'
LENGTH_DUMMY = 'proof/noise-packets/length-dummy-evidence.json'
HEADER_DEADLINE = 'proof/ideal-attestation/header_deadline_mass_evidence.json'
PUBLIC_HEADER = 'proof/ideal-attestation/public_response_header_evidence.json'
CAUSAL_ROUND = 'proof/ideal-attestation/causal_round_loss_evidence.json'
TRIAL_SAMPLING = 'proof/ideal-attestation/causal_trial_sampling_evidence.json'
RECORDED_PRODUCER = 'proof/ideal-attestation/recorded_producer_agreement_evidence.json'
MODEL_ANSWER = 'proof/ideal-attestation/model_answer_agreement_evidence.json'
PRODUCER_STATUS = 'proof/ideal-attestation/producer_status_evidence.json'
POLL_BUDGET = 'proof/model-decoder/generation_poll_budget_evidence.json'
RESPONSE_RECORD = 'proof/model-decoder/response-record-evidence.json'
TRANSCRIPT_KERNEL = 'experiments/static-sha256/noise-transcript-evidence.json'
SERVICE_RECEIPT = 'proof/model-decoder/service_receipt_evidence.json'
FIRST_FLIGHT_KERNEL = 'proof/model-decoder/first_flight_verdict_kernel.log.gz'
FIRST_FLIGHT_COLD = 'proof/model-decoder/first_flight_verdict_kernel_receipt.json.gz'
FIRST_FLIGHT_EXPORTS = ('CANDIDATE_SNOW_DECRYPT_ABI_MATCH', 'CANDIDATE_NOISE_READER_TAG_DECISION',
                        'SNOW_HANDSHAKE_TAG_RFC8439', 'CANDIDATE_NOISE_READER_COMMIT_TRANSCRIPT',
                        'CANDIDATE_NOISE_READER_AUTH_RETIRE')
FLIGHT_STREAM = 'proof/noise-packets/flight-stream-evidence.json'
FLIGHT_HISTORY = 'proof/noise-packets/flight-history-evidence.json'
QUERY_DRIVER = 'proof/noise-packets/query-driver-evidence.json'
INTEGRATION = 'experiments/static-sha256/integration-evidence.json'
ACCEPTED_REQUEST = 'proof/model-decoder/accepted-request-evidence.json'
OPEN_LOG = 'proof/model-decoder/snow-open-complete-kernel.log.gz'
CLIENT_OPEN_LOG = 'proof/model-decoder/client-open-kernel.log.gz'
CLIENT_OPEN_EXPORTS = (
    'CLIENT_SNOW_DECRYPT_KEY_DERIVATION', 'CLIENT_AEAD_VERIFY_AND_ROUTE',
    'CLIENT_SNOW_DECRYPT_DETACHED_FRESH_KEY', 'CLIENT_SNOW_DECRYPT_MATCH', 'CLIENT_SNOW_DECRYPT_ABI_MATCH',
    'CANDIDATE_CLIENT_OPEN_INSTALL_AND_DISPATCH', 'CANDIDATE_CLIENT_OPEN_RETIRE_AND_VERDICT',
    'CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT', 'CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH', 'CLIENT_SECOND_READ_OPEN_GEOMETRY',
)
CLIENT_LOG = 'proof/model-decoder/client-second-kernel.log.gz'
OPEN_EXPORTS = ('MUSL_COPY_SUFFIX', 'CANDIDATE_MUSL_MEMCPY', 'CANDIDATE_SNOW_OPEN_PUBLIC')
CLIENT_EXPORTS = ('CANDIDATE_CLIENT_SPLIT_HKDF', 'CANDIDATE_CLIENT_SECOND_LOW_ORDER',
                  'CANDIDATE_CLIENT_AUTHENTICATED_SPLIT_CALL', 'CANDIDATE_CLIENT_SECOND_REJECTS',
                  'CANDIDATE_CLIENT_SPLIT_KEY_SAVE', 'CANDIDATE_CLIENT_SPLIT_INSTALL')
X25519 = 'experiments/static-sha256/client-x25519-evidence.json'
SHA384 = 'proof/client-sha384/evidence-one-update.json'
SHA384_PRIMITIVES = 'proof/client-sha384/evidence.json'
P384_DISPATCH = 'proof/client-p384/evidence.json'
P384_SCALARS = 'proof/client-p384/scalar-evidence.json'
P384_IMPORT = 'proof/client-p384-import/evidence.json'
P384_ORDER = 'proof/client-p384-order/evidence.json'
P384_REMAINDER = 'proof/client-p384-remainder/evidence.json'
P384_CALLER_WIDTH = 'proof/client-p384-caller-width/evidence.json'
P384_VERDICT = 'proof/client-p384-verdict/evidence.json'
COSE_SIGNATURE = 'proof/client-cose-signature/evidence.json'
P384_INVERSE = 'proof/client-p384-inverse/evidence.json'
P384_PRODUCTS = 'proof/client-p384-products/evidence.json'
P384_WIDE = 'proof/client-p384-wide-remainder/evidence.json'
P384_AFFINE_VERDICT = 'proof/p384-affine-verdict-bridge/evidence.json'
P384_AFFINE = 'proof/client-p384-affine/evidence.json'
P384_WINDOW = 'proof/client-p384-inverse-window/evidence.json'
P384_MONT_PRODUCT = 'proof/client-p384-mont-product/evidence.json'
P384_WNAF = 'proof/client-p384-wnaf/evidence.json'
P384_SEC1 = 'proof/client-p384-sec1-math/evidence.json'
P384_SQRT_POWER = 'proof/client-p384-sqrt-power/evidence.json'
P384_COMPRESSED = 'proof/client-p384-compressed-set/evidence.json'
P384_SET_AFFINE = 'proof/client-p384-uncompressed-set/evidence.json'
P384_KEY_CHECK = 'proof/client-p384-key-validation/evidence.json'
P384_KEY_COPY = 'proof/client-p384-key-copy/evidence.json'
P384_KEY_FILTER = 'proof/client-p384-canonical-point/evidence.json'
P384_KEY_OCTETS = 'proof/client-p384-point-octets/evidence.json'
P384_WIRE_EQUATION = 'proof/client-p384-encoded-equation/evidence.json'
P384_EQUATION = 'proof/client-p384-equation/evidence.json'
P384_FIELD_INVERSION = 'proof/client-p384-field-inversion/evidence.json'
P384_BATCH_AFFINE = 'proof/client-p384-batch-affine/evidence.json'
P384_POINT_BLIND = 'proof/client-p384-point-blind/evidence.json'
P384_BLIND_CALLER = 'proof/client-p384-blind-caller/evidence.json'
P384_BLIND_STORAGE = 'proof/client-p384-blind-storage/evidence.json'
P384_CTR_DEVICE_FALLBACK = 'proof/client-ctr-device-fallback/evidence.json'
P384_CTR_PRIMARY_SOURCE = 'proof/client-ctr-primary-source/evidence.json'
P384_CTR_PARENT_SEED = 'proof/client-ctr-parent-seed/evidence.json'
P384_CTR_INSTANTIATION = 'proof/client-ctr-instantiate/evidence.json'
P384_RESEED_SCALAR_CONTINUITY = 'proof/client-reseed-scalar-continuity/evidence.json'
P384_DRBG_CTR_STREAM = 'proof/client-drbg-ctr-stream/evidence.json'
P384_RESEED_AES_PHYSICAL = 'proof/client-reseed-aes-physical/evidence.json'
P384_CTR_POST_RESEED = 'proof/client-ctr-post-reseed-law/evidence.json'
P384_CTR_RESEED_TRANSITION = 'proof/client-ctr-reseed-transition/evidence.json'
P384_CTR_FIRST_RETURN = 'proof/client-ctr-first-return-law/evidence.json'
P384_CTR_REKEY_LAW = 'proof/client-ctr-rekey-law/evidence.json'
P384_CTR_BLOCK_STATE = 'proof/client-ctr-block-state/evidence.json'
P384_RETAINED_DRAW = 'proof/client-p384-retained-draw/evidence.json'
P384_BLINDING_RESERVE = 'proof/client-p384-blinding-reserve/evidence.json'
P384_PRIVATE_BLINDING = 'proof/client-p384-native-blinding/evidence.json'
P384_COMBINATION = 'proof/p384-native-point-combination/evidence.json'
P384_NATIVE_CONTRACT = 'proof/client-p384-native-contract/evidence.json'
P384_DIGEST_LIFETIME = 'proof/client-p384-digest-lifetime/evidence.json'
P384_SIGNATURE_INPUT = 'proof/client-p384-signature-input/evidence.json'
P384_CONTEXT_POOL = 'proof/client-p384-context-pool/evidence.json'
P384_BLIND_GROWTH = 'proof/client-p384-blind-growth/evidence.json'
P384_POINT_MUL = 'proof/client-p384-point-mul/evidence.json'
P384_SCALAR_FLAGS = 'proof/client-p384-scalar-flags/evidence.json'
P384_FIELD_ADD = 'proof/client-p384-field-add/evidence.json'
P384_FIELD_SHIFT = 'proof/client-p384-field-shift/evidence.json'
P384_FIELD_HALF = 'proof/client-p384-field-half/evidence.json'
P384_FIELD_SUB = 'proof/client-p384-field-sub/evidence.json'
P384_MONT_ENCODE = 'proof/client-p384-mont-encode/evidence.json'
P384_MONT_DECODE = 'proof/client-p384-mont-decode/evidence.json'
P384_POINT_ADD = 'proof/client-p384-point-add/evidence.json'
P384_ADD_ERRORS = 'proof/client-p384-point-add-errors/evidence.json'
P384_ACCUMULATOR_ERRORS = 'proof/client-p384-accumulator-errors/evidence.json'
P384_POINT_DOUBLE = 'proof/client-p384-point-double/evidence.json'
P384_MONT_SHORT = 'proof/client-p384-mont-short/evidence.json'
P384_MONT_CONTEXT = 'proof/client-p384-mont-context/evidence.json'
CLIENT_CERTIFICATES = 'proof/client-certificate-links/evidence.json'
OFFER_SIGNING_HISTORY = 'proof/offer-signing-history/evidence.json'
CERTIFIED_SIGNING_GAME = 'proof/certified-signing-game/evidence.json'
OFFER_SIGNING_REDUCTION = 'proof/offer-signing-reduction/evidence.json'
OFFER_VERIFY_BUDGET = 'proof/offer-verifier-budget/evidence.json'
SIGNING_REGISTRY_BUDGET = 'proof/signing-registry-budget/evidence.json'
ONLINE_SIGNING_ADAPTER = 'proof/online-signing-adapter/evidence.json'
INCREMENTAL_SIGNING_MONITOR = 'proof/incremental-signing-monitor/evidence.json'
SIGNING_KEY_IDENTITY = 'proof/signing-key-identity/evidence.json'
MONITORED_SIGNING_CALLBACK = 'proof/monitored-signing-callback/evidence.json'
SIGNING_CAPACITY_BOUND = 'proof/signing-capacity-bound/evidence.json'
SIGNING_REGISTRY_PATTERN = 'proof/signing-registry-pattern/evidence.json'
RECEIPT_OWNER_ADVANTAGE = 'proof/receipt-owner-advantage/evidence.json'
RECEIPT_OWNER_SIGNING = 'proof/receipt-owner-signing/evidence.json'
APPROVAL_QUERY_ORIGIN = 'proof/client-approval-query-origin/evidence.json'
OFFER_VERIFY_QUERIES = 'proof/offer-verifier-queries/evidence.json'
RUST_EVP = 'proof/client-sha384-rust-evp/evidence.json'
HKDF = 'experiments/static-sha256/client-hkdf-record-evidence.json'
WRITER = 'experiments/static-sha256/client-complete-writer-evidence.json'
STANDARD_WRITER = 'experiments/static-sha256/client-standard-writer-evidence.json'
AGREEMENT = 'experiments/static-sha256/native-honest-handshake-evidence.json'
RESPONDER_CALLER_SEPARATION = 'proof/responder-caller-separation/evidence.json'
SERVICE_CONSTRUCTOR_PROFILE_TRANSFER = 'proof/service-handshake-profile-transfer/evidence.json'
CONSTRUCTOR = 'experiments/static-sha256/native-responder-constructor-evidence.json'
QWEN = 'assurance/evidence/encrypted-model-linux-2026-11-28.json'
RECEIPTS = {
    APPLICATION: 'be7dffc8a8f734c1ba06d4d4ac9bf01a032fd5a54d9c8d7ce922205b03a4607c',
    COMMITTED_HEADER: 'eb6aeb64decd29c6aee1e2f8a98b07de02ce26c0655f1d74523408ddab93fcb9',
    ENROLLED_CALLBACK: 'a8b9008489df08447ce8486cbd5eb738c3e0a1338903f318afe38a9c11bbee59',
    ADDRESSED_CALLBACK: '88ef57744fbaf09060ef7f1de992324c62353ad6d85a3ca879e347ac40f4cca0',
    CALLBACK_PRIVATE_LOSS: '7837d6751c08c02ad289b659fc8efaa59541716caca60657643e1cf2149fe2d9',
    POLL_OBSERVATIONS: '8152b0a8a6d330190fe460aacb01c52d2975dafddff99dca61f57cd91a95c2b6',
    HEADER_ROUND: '4637fad4663a4032ceb1fc9162a418eecfea84b1017b513bb8bbb12af8c929b4',
    HEADER_OVERLAP: '786a693cc6e003fe82353e58fd4d3be3a1cfa96a0528f6e2d913b559f8e06706',
    ROBUST_HEADER: '9781817768490398a5c7f821fc4b41c73f2c4481b1bb610add08d038af5efb7a',
    JOINT_BUDGET: 'fbbfcd8ce4df5b371377680c5bd93a07d8f860fdcb3235f7c93e77195aa539e8',
    MEASURED_APPLICATION: '54cca1ff1cc4e1bf0df492a2b73a3396bda79c7e89c8c34373074109885f7f6e',
    MEASURED_CONTINUATION: '3f19267649230fc16aa7498d56053f5d0fbad684a786aa0d2db5567e24ebbb63',
    EXPONENT_LAW: '03f5e5b5e6ae3588a1e312b6ef84570f6c9de640b25dcb007eb830e8ee5f3b6c',
    INDEPENDENT_KEY: 'ec4e665527201cd0c30cb6ea91e484fe6799da8112193eaced4136523063295e',
    NATIVE_PAIR_COUNT: '0032fd8a22e56f3c3c7831629705139673e716ecd0afd3cf593f827aebd0d2cb',
    RETAINED_DRIVER: 'd1e17ba9013bd4137e581cc95bd42e68dec5b97667a1f724012d53e11361fb06',
    PUBLIC_BOOTSTRAP: '6a89065d06600fa323c972e0381290e970903cc813c7dcb3d30ebf1651b8853d',
    REACHED_APPLICATION: '36e79109fd40517447710fb0f5abe82bed5f6678912731b8abcac3aff805f0f7',
    ISSUER_ORIGIN: '8ab8ed53bc9f5cc85c3c293b156f00f5c4b37141d3d4672d77b71b74098271e9',
    APPROVAL_GAME_MARGINALS: '742640ccd223d9bd24132e2a3fc8ef2b6cac4af396278e147956cb568b5f7586',
    APPROVAL_SIGNING_SLOTS: '8560940c1841d73d044bbfda3325485f3cbf5e5c3ee8afcdb445000d1de1c6a3',
    APPROVAL_STATEMENT_REUSE: 'e04c6322704cd44f613299eee578e4530b4b629105c6e624368345f48640c71a',
    DISTINCT_APPROVAL_QUOTA: '9e8c2615287d81a7b710ec22266d90cdf6b22ad06b3ee0cd33d4cab3ef935378',
    FRESH_RESPONDER_TICKETS: '245774025ea3a2d163710631ad534f25c3eb4f6488647fbd21f59f3c5c0ad2b0',
    FRESH_ISSUER_RESPONDER: 'e263c15fe6a189e6685ce866e1e2c13501e4717f737e64c8214c90b650940c8b',
    MEASURED_SERVICE_PRELUDE: '2e324fadefef65922ca3d6f885ccdc164a88d836beeda94700ed3f759e207ab5',
    FRESH_ISSUER_COVERAGE: '73d41be81097b387dff6f364ec74c70143f45e82701aea8bf35fcbe405254732',
    ARCHIVE_HISTORY_BOUND: '6e43777f5392a22f3f7fed528d3eed9c9b2864e08be0e8c8ad27e97fde15d823',
    APPROVAL_GAME: '6954e0aba11dcde38bfb4c03134a2e840ac5b903e371bd17af59a36e42833fdb',
    HASH_CARRIER: 'b5a821e13ec889b0ce2cda568994f7a41daeecbaf5754bb96e527b008c681a7b',
    SHARED_ONLINE_APPLICATION_DRIVER: '479912c5b62f10f3bbc77196e24ecfbd4df3ba0fbac0b683b5d0469bd465c4c7',
    ENTROPY_KEY_HAZARDS: '179836acf4716d9f966bda637fb4b75f81c9c819d375f042889b37d64c53bca2',
    STOPPED_ENTROPY_APPLICATION: '73ffc4a381a1fe9d1333ff7c8a50915aaec0bc14bce651ae964e0797f775e8bf',
    JOINT_WORKLOAD_REFINEMENT: '59ecb3ba605ec3074ea099af4521b5c6128db60c4252dab85ed83d4b2cf6232b',
    RELEASE_WORKLOAD_ESTIMATE: '27f2dfd0a323514e8e5900345076c956c363ddba83efbb972648e864dcc5078e',
    PACKET_ODH_EXTRACT: '426129773c5ac41b308ff6468ff7fd6fa5ba6702c95e6c77e755465ab9cb394f',
    HASH_COLLISION: '656b55bb215ae59dda3990a39d73bdc1fbccb54a2aa8f62481185e021d9d2c17',
    HKDF_PRF: '63c1309a029d875c45717836b088b8db1bd903943c5ecda5a6745551ed4858d7',
    TRAFFIC_PRIVACY: '9cdeb089d7c9c5e32fc8e139ceba3aad6fd836fb08980d57d024a195599ec455',
    EMPTY_HANDSHAKE_PRIVACY: 'f688b80a329868164762346e0712a14d41cbe68fb95bb5df98cb866456a00588',
    PACKET_PRIMITIVE_CERTIFICATES: '340bd50d5498d683e4c8a131ccd462d6c19175acf91d4100da6de2d019f75e84',
    PACKET_EXPOSED_TESTER_WORK: '7df90828e48211d3cd603eade50e702f1447f0ead4350ced65e1bc86f93650be',
    PACKET_UNIFORM_SIZE_GUARD: '18ec66930e6e171eb239b65fc90358cb12a3b3bca15e065762a01ff530ea00a0',
    PACKET_EXPOSED_INTEGRITY: '8ead72efe1ccc38d692d5cb4cfe035c02305a015b964c9802baade553efa564b',
    PACKET_BLIND_WORK: 'afc6910112d7648e58a4ea80b6b72a0ee5ed48139715c6adfa7bf92b74cfaf53',
    PACKET_BLIND_INTEGRITY: 'dbdf19b99744b6a400390bc84c63a3bdb7a628583ea75a773f3f95a9757229a0',
    PACKET_RESOURCE_FRONTIER: '04c9530ff174321e1d384d4efc646b0e0a18a2785399f73f97fe73b72a0def22',
    ISSUER_PACKET_APPLICATION: 'ff6a0946417dcdedeabf57fc55a46ab73cece210a1b55745d71549a1eb4cb66e',
    STOPPED_ISSUER_HANDOFF: 'f9e724e34458fbaa83292f5743365e9d52c176ab09513b5fe8a04b74108c556d',
    CAUSAL_ISSUER_SAMPLER: '184f6981225f5b0d727b610473eced861fac9a2ab956ee2b03adf67b24e399cd',
    ISSUANCE_COUPLING: '3e49bc611040ee367adc76fb12e8661eadc79ef51e9f6727ecf3e4ce0deee082',
    ISSUANCE_REFINEMENT: '10aa203777f671ec8335ce6514e5ae936338d3eebdd87de08aa6e27f8574dc0a',
    MULTI_SETUP: '607d3b5fd0cc60f15f4818166e887179ec4a41fbe0412951ec1a61eb922cc03c',
    SEQUENTIAL_APPLICATION: 'e0c077fd1c13be41c4a5e732c0ed03752c0f9fd5ddf6c955ca35b52ea83cfd04',
    PACKET_RUNTIME: '099f56901acae105ddd9e096bde60679c12b750ff4efe5b3620f3d2b33d5f2bb',
    SEQUENTIAL_QUERY: '9c61cf6a3cec83428185f34af4c14a9c78725fc81afd6e6fa8824a76c0c38438',
    SEQUENTIAL_CALCULATOR: 'd2c322a4a43aacecde7f870f96043ca881bf4ac2c02137865fbccf7d1587c3cb',
    LINUX_CLIENT_ENTROPY: 'e3593e3fa10aee975499a1a9bdc4ffcb2f8f6327f9c391ddda9acc17a6ec0ce2',
    LINUX_CLIENT_SAMPLING: '71f1869bea8b73f3c600986950c78f7fe75c1044dd4388013a20460c460b8310',
    CLIENT_EXPOSURE: 'd83e5767911f8014ceba337f135d0e606a0cae5f2c5f3f6633fcc07fb277b6d4',
    TYPED_SETUP_REPLY: '4e52aaec6e6ee521675815aee2ba91c2f3b9a2cfb7f1589f6d3927e66ed6fe09',
    SETUP_POPULATION: '8d82326c7ded9268fd7b8267d20bf70bf56462a01bf1a0c0537401ecde24a581',
    MEASURED_OVERLAP: '224febd5d5839e7b46b8fba37665b3828dfdb9759da43b97e77920eb6cbddb89',
    APPLICATION_RISK: '7926c1b1b52fc1fa7b183fcd4768a2f9c023956c6453542d525063ae39d1fcdc',
    APPLICATION_REPLAY: 'af2ed343f1ef0b514c5063a145de9c94fe113fbf68fc753f1bc6652118e8223e',
    REPRESENTED_SETUP: 'a6363fec7a0b4461ac6f11be7eb24f56daa0704bf35fb2b7c42f72184b053cb9',
    REPRESENTED_REPLAY: 'a34f1443754c072d9107fd3a38805e5f128d41fac69dabd9a3332b9cfc997bac',
    RECORDED_ACQUISITION: '55a0b83f193db5d922f24024a9052edd2fe0f876032be13ff8d8e2ea8f14240f',
    PUBLIC_ACQUISITION_REPLAY: 'a9708c508d4558e69c8f62c0b95a9ea722c3d9365df6f9b36b7a578ce6694806',
    POLICY_MIXTURE: '0d4f84e5c777bd411b1fb4b17c20d42d520d73cc95097d9ee6a532d4ac2f3781',
    RECORDED_POLICY_MIXTURE: '0a4f116376cdf6c8129037e227efdfeed0ac2fbc346f52935e3642cdfba87c7d',
    INCREMENTAL_STOP: 'e63b31352b9fdc97ca878c2e962168af7708cb0c9a744bc9d01883c6daac11f9',
    INCREMENTAL_OBSERVER_BUDGET: '657093c9dbb55b5c4279871d54816e5feacd6a3c691af043b89efb890e8d82e4',
    STOP_OBSERVER_COST: '61121d9999f316d45388a1c3af67c47ad4377bfb6ce173e03db815f61d41ceef',
    CENSORED_NATIVE_REPLAY: 'dd82e235c34abacc1ec595c2d6ac16ef952b20e7edf22461cc77a688bf495cdd',
    STOPPED_PUBLIC_OBSERVER: 'e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929',
    OBSERVER_ENVIRONMENT: 'e3d2f927009d18b7c79a14045dc516ec3ce16e904fab1a254cbb46deee237729',
    NATIVE_RELAY: 'be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee',
    CENSORED_APPLICATION: '8c2437eb3d2c864b43568520f15bfd6143afb2943f896b4624c24e77b06a2c29',
    ATTEMPT_OBSERVER_BRIDGE: '1d04939480696779defcc81e54f7e0f8129d555e571e23b9860dd9d0d2651186',
    ATTEMPT_EVENT_FORMAT: 'b92973932d692a6c3c5795af598f98f384a09b58c35f4c3253f1ad927860dd60',
    ATTEMPT_EVENT_APPLICATION: '52a2deb99256097a357fc5293049cf4656cde55b3f32787a805955b5d204711d',
    CLOSED_PUBLIC_APPLICATION: '19334fac49a49e3479e944e17f22bf37c2baf78903fe9039712562829d69841e',
    CLOSED_PUBLIC_REPLAY: '16810698343b8fd4aaca3589492a02e16ea3fa68ca93bc9acafc5c37de422314',
    INITIAL_SEED_APPLICATION: 'd6157d906c26115965b911507d70561f5384a5847f59a2e3bac3a2da2a0a07ed',
    PUBLIC_OBSERVER_PROJECTION: '1a7cc18b687201f649386f88c54937877432145ccfef2024fb54886aae8a0d02',
    PACKET_CONTEXT: 'ae611b1cf13015362da517d7f769f88e32d5d003015ac2beb538d87679c5e778',
    GLOBAL_PACKET: '80f8cd75dda342881ea7d39f6de0ac6253a0cd6d8b3831b3f325f8326e2a4767',
    CONDITIONED_PACKET: '12d99e09e2bb2910ab2fb84865448c5751db84f76266ce2f04f2be4480779bf4',
    MIDDLE_PACKET: 'ac8a9fdcf8639379e74e882f03f33117874f3d88947858a68ee2c143a057ebae',
    PACKET_ENVIRONMENT: 'c71668c3cace4b854262d9f3d526e0bc900fd3e924b7e9f16ed989bb9cf03670',
    PACKET_MATH: 'db1d975d780997f78558231c8d32776fcdbff01c2ff604504f52aa01df8fa9a4',
    PACKET_RISK: '6b051f9173000e6a8e2baba35617d8eac1ab6ab0c89763d7741ddf399695b981',
    LENGTH_DUMMY: '170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150',
    HEADER_GROUPS: 'f1aed64b3baad5db749d3d13bd99d98a263675f79c066286fdb3995a3f3daa17',
    HEADER_DEADLINE: 'c5c8e08bf70b90b29f4f8b2d367091eb236b99c34b4687326ec396f354ea761f',
    PUBLIC_HEADER: '5d010951f8ac745daaaabc309b717f06d265451a506dfe40abfc3932b58a6c20',
    CAUSAL_ROUND: '8b93ac659a2e47086f1ee4ee06d49e99a05a98a6bccfe6a2e61938ca5da967b2',
    TRIAL_SAMPLING: '26848d51a685e8a13306a1c878795661906e3b75a12cd6350be4414a68e7dfd7',
    RECORDED_PRODUCER: 'fdf3e50457f76f110875c5fd953798eccce7a5ceca0a0865aeef7e845dfb2a2d',
    MODEL_ANSWER: 'f4b9c2d6c1cb1b5d1d7f77f83d601fec4b8c046c06dfc2df71779efc358b4595',
    PRODUCER_STATUS: '5edb4a3160040a5af0fdeba5075af6ecabcb8aecda3986b6b651587bf089e3e9',
    POLL_BUDGET: 'e3e5944596827e20572edc2d6c3fb9fd04e950d84e4939342210c2420a78f076',
    PAIRED_PEERS: 'bd3bcfa58498555e42142486cb7e2497e43fd9e7c13046f4009e5b6bfaeccbe6',
    PAIRED_MODEL: '8681cd7165d7f676b5b0b23dc91c13410ae1fc7589c1d33ef8c89ade32b8c5bf',
    CLIENT_HANDOFF: '1f55bf4ac42b560198ce3973db94894b55b53d363f3caa9394830194d4d8c6dd',
    SERVICE_HANDOFF: '1294ac78ee54c970d1b2076e3835106ddbd68d521a3d8b45b0ef58e6f9ada933',
    CLIENT_REQUEST_SEAL: 'b8db9284f91820c903d97b022c660e430a4e799827dfafb68ce150ae5302055f',
    RESPONSE_RECORD: '70cf64007f2ebf5f3ef976b84195a61afa3896979bcec602b7d3faa11494eb98',
    NSM_RESPONSE: 'c23628f6a5f230d59ec3d0e31c1e59c373f47f128a536999a6372224d4069802',
    NSM_INTERVAL: '70b0ad46804413d9e547e79a0180bdc45a6d543246f1263f12b0768b232a4256',
    CLIENT_APPROVAL: 'b1da23377b8a32395910fe41a0a59e75458107eebd4e329b76a74d7146b2b706',
    CLIENT_OPEN: '95ea223b6819d76158c7e0a0f838bebfa9a16b8aec73127366e0c1212471a945',
    NSM_RETURNED_RESPONSE: '6af36c60fe4e7b8acf52ba11d6b9069b63e7b6e3347e5b20c46523dca50e8520',
    NSM_FAILED_ISSUANCE: 'cd9e4f9941085fe77b1136f868cdd1d4f9003e7aa18b7ac669f01a425253c4b0',
    NSM_REQUEST: 'a7098e7532d2c25354bc7ad78078b98a7d891a9074d38fc8ec65c2233c4663cd',
    EIF_BOOTSTRAP_IDENTITY: '0a8c50df443036c048737f2d1cde89d4508c3a19c759b3ec699a0a0d76607edf',
    EIF_MEASUREMENT_STREAM: '1afe1f6f86f6b13920f6307a0e1cbb1f137dd226ad9202b3651c71eb67b229a8',
    WORKER_CANCELLATION: '07eb426a0bf7894908f2912cd7f8d4cd7c76228bccd7099191554a0e89b970b9',
    COMPLETED_CPU_EPOCH_INVALIDATION: '18a0eeb65d046ed05a66fb1831fc31de509bd295a533926227231df6728d7496',
    STOPPED_ENCLAVE_EPOCH_CUSTODY: '684edd42335a0796d2d7c4f91d297def26d0617579870ada582bde12ecc7b485',
    RETIRED_BYTE_CUSTODY: '7dafba7aaeffa25e5fd3d0d06049a3e75372c5090fd36057fdcfd4fa9841c7a1',
    RETIRED_INTERVAL_COVERAGE: '05ed91af92f099a4268a26551d040c7cc0bc0488c4bb50ef8a271e2787d5f77e',
    GUEST_WORKER_REUSED_FRAME_CLEAR: '0ccfa7e740ee3007282c9d54f5234bb1a91117f7541fd840876e2fe243506cbe',
    CANCELLED_WORKER_RETURN_WORD: '891e1b4c40331c9600487679cf2fe8594753f59f0ffdb95033e380fe26688d5d',
    INTERLEAVED_EPOCH_CUSTODY: '36d6910050e9d9cb61289ddcc3d17ee2c255a2ce192224424c7e09ffadc20a00',
    RETIRED_EPOCH_HANDOFF: 'a925fefa107ec93ab10005f674edfb643c6863f1e0a0b29c2f598474b4203430',
    GUEST_WORKER_PAGE_RELEASE: '84e56c7fad081a7f36626f669d85c475c97aa9618fce2548498c84a350d54c54',
    GUEST_WORKER_ANONYMOUS_PTE: 'ede10d97e60679ce7ce24672d15a4fa04dfdd6ea70bf1f1abe593d5f661b5a98',
    RETIRED_FRAME_TRANSLATIONS: '8b1aada3323ee754a9b4596941acc59d3f8b714d8b23c04c15bc9f21ba4631a1',
    GUEST_WORKER_CONTEXT_SWITCH: '58b22bba4a3c14d88e4e66f2242b10b62ae0198a19a536e89d44efb38a5af6d9',
    GUEST_WORKER_PRESENT_PTE: '8404c15f4dec467b0a7b577015cb83a7966d23de79b0a3cdd6b246832647c68d',
    GUEST_VSOCK_DEQUEUE: '78f75eb03a45b7474b0c3126d2324c3375f324785991959d0305a43a6340aebf',
    GUEST_WORKER_EXIT_MM: '486504612744cd1441451ba01b48ecb4ac4834a3531d25c90e16c3682030acb9',
    CANCELLED_WORKER_LIFETIME: '999d72c3d740efb7b75e69ed881d4380b01b85f7bb13b51c64c8c130399dbab1',
    WORKER_LIFETIME_CONTINUATION: '45442adc37b7bc022508f843a43addd81aae09678ef4d95f29873d56d2bfd294',
    DECODER_RETURN_LIFETIME: '5e4f89ae198a8ddcd569101a7a05607f6832855e6886572728f07623936143eb',
    RETIRED_DECODER_RESPONSE_WRITE: '048d6cd2c4d834b075fe3d6f915eba290e6805d1489e06d2b232e743d5bb8668',
    RETIRED_DECODER_BOUNDARY: 'eee1a521bf78279fdcf3c146a0a7f7535cc5f79e64fc7fc245f08f9a2ca8e035',
    WORKER_TEARDOWN: 'ecc4a76a9845c1041669ad49457c2209ff76459df1efed77bc656081005066da',
    ACCEPTED_SOCKET: '8dffe5dace484e51e6ac2c0aded0ffa9f51b515aa1f848f78d361978faca116b',
    RESPONSE_FRAME: '1b13f95ea3a9165e6170e6e20d34285c2bfa49b545ba166ce2b8f5c3d928843d',
    HARDEN: '50222e9ad445a8dd94db3cb537fae049e671c529c9b722088aa0f4287b91ecf9',
    BOOTSTRAP_PID1: 'af852a66319f060bd516e145156eb0f13080f6f37932ea2e2193b8f2c7824858',
    LIFECYCLE: 'eda0e21ed91290c9bc506e1e89fa58273541ac0bb395fff8f152aa1045c7a3da',
    BOOTSTRAP: 'd1ea7c4a54bd17c5f38a54866dc41ab9636756c1c2b88900a03994713167157b',
    OWNED_LOADER: 'd379e5bb1b249746083c2d66704aa8b6bd82b987e457deb7db6d3071b588d45b',
    NUMERICAL_SHA: 'c94cac093682d9ff88cac47937d4ad64f5b7aeba8bfa31fee9462348a22657d8',
    LOADER_SHA: 'a59c1a7064c9fc1bb8bd7f7023ed2650d4d116531cb7373e269cf0be06dd3ec1',
    CLIENT_RECEIPT: 'fe48ec4b20b248fd0b9df349bec472a415ba375dc95e08f5351edd08288552aa',
    FINISHED: '333d31cdb720753b1b481709837bdf07e65196e0ca75767832a331f84bcbec48',
    TRANSPORT: '249430051600fa80c856bdedd20c40023868860d1933054e90cdb5c7c26b98f0',
    TRANSPORT_OPEN: '6070e423b226ffe60d782da4273e2d5e97456afb60df3c381215242ac71fdab0',
    OPEN32: '3954d941422f155d503af20abee9cb4feb79e3445e11fa19f3bdaa0542bcd00e',
    OPEN_LENGTH: '94edd70e90c7a656689f63c16599431d0bb4b6c1e7f3c1e2086a43889888af97',
    OPEN_VERDICT: '63921c8bfafb88ddc4c8b891f53bcd7f3da5ae40810283b385bdbbafeb3f7aa0',
    PUBLIC_OPEN: 'c8c097e8057a1e18908b67d9a411c1beedbb28b44d60aadbfd309415e66f65d8',
    COMPLETE_OPEN: '4905e5fa73b7849daf2bf0761d6ef7a412d69fa4be5d2fd17bc8fff03c21e6d8',
    FRAMED_OWNER: '6a9032c748c8a1fc096a988efc270ab3bdbb26b8e930dd4d334604ce1caba0bd',
    OFFER_WIRE: '8867af9fc80e74b510560b619b8ae47acc01f97368736050778907dbbba56aa7',
    PARTIAL_OFFER: 'c9d2b3f8fc7bc328d1faca0183dacdca0fc8f00b6bf0cbb5957e33f03e53dfa5',
    HISTORICAL_OFFER: '8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb',
    POLICY_WIRE: 'c07d0556d7cbd846553495a37791b434af2fcade61227e4cc9919d70a9bd6271',
    OFFER_POLICY_FIELDS: '5df4b4414da6669ec49db8a9b13a72fdb02f717591bd89f371645524648a721e',
    PACKAGED_OFFER: '8651e7a32f0e730069855a45589d37f35557af55c0c0f97b6500ad1f084d17ea',
    MONITORED_SESSION_OWNER: '29d4a31ce24912e697eef1316a2c231c7c38837701784ff899bb758f2cde6a11',
    DUPLEX_RESPONSE: '8052fd3fd2b0220f0528ba232f84d5d2c22f0b79efb301946cd574d2fceee6d2',
    MONITORED_CLIENT_SESSION: 'a61aaec07c36de3e802623c9fd8a369e1f20ba8191ea6b09dfc0d34e501d85a9',
    OWNED_DUPLEX_SESSION: '0e49159c1b248bc3190de5488c35356946194eebd5ea761230aa535a1a0dc2f9',
    SOURCE_TRANSPORT_HANDOFF: '58d45950b5ca9794e322d9f8fb0aefd4b5e6d6787405ea8827d9fb5519b0e8a7',
    DUPLEX_TRAFFIC_KEYS: 'd51019c5cf156b84c844d59d55c8c53cb8c7ee8b6971962bdd1a30a35c09c068',
    OWNED_NOISE_EXCHANGE: '9b91d44221d70d94cd477e4a32675c030177bbf04a26c3a40eb82e366539319f',
    MULTIPLEXED_RELAY: 'b677f4f08631c15d7fa0cd24e66ae7c34cdba47a75394eb25df2f498f8358fae',
    RECEIPT_INTERRUPTION_REPLAY: '68a43cc75bd3e04eeea8cea93c93018b753e45a2bf6ffbc7f8c2d233dfd98f38',
    INTERRUPTED_SERVICE_RESPONSE: 'a3ec2be747b4c23c9f49668fef5c2a49b148130fee2d80a02ac8539097a7cb57',
    INTERRUPTED_CLIENT_EXCHANGE: '997c5e1508d91befa11cf3c8288979b599010e59c5c9780e62459f224a2e7468',
    RELAYED_HANDLER_OUTPUT: 'b60fbd20cf5149ed14ef3cd9b7fcd9e44e883b2b4bbf5683c2245b004e87d055',
    PACKET_AUTH_COST: '2d3dd0cdfbc43eaeee4bf7d43b10ded2bea7602ab0ed231260e4efaee8eb6795',
    CAUSAL_RECORD_AUTH: '1d6345e2153a671bc98ce862f9cf804e9e5ed2b027412f1274f994240aa8c838',
    ACTIVE_RECORD_EXCHANGE: '704166f98c8a4494888e52dcb6809134feeabe2b1e3056170d63bd56c43e1c8d',
    PACKET_AUTH_ORIGIN: '53bbf6d78e1c6b0e038923a1c51de9a8eaa0429d9eeabc9f85dde05e74dc6fd8',
    APPLICATION_AUTH_BOUND: '94666acd17cc73d95b9cf2eedf9f3d68e332fc55e5e1e6c2183370ea68ed43f8',
    SOURCE_RECORD_INTEGRITY: 'b59f90f839cd555f3c9512eb127d5522b9c5b6274d025f9e93177b3521f53cde',
    NATIVE_PACKET_EVENTS: 'efea4ff019e20766220536e4cf4de79ae59e1d9fa2a09b15bb8cfee4da76f1c1',
    NATIVE_CLIENT_RECORD_SITES: '4d1a75f82a5382a0e58687e545e4d79b5d31b206e8a3d1011f3132d5608de387',
    PACKET_SCHEDULER_RESOURCES: 'f2974010dea5d7cc624f474fe8049308ac7521707b442c38eae26e086bc5a468',
    SERVICE_REQUEST_OPEN_PREFIX: 'add31e6cf42fd2275a57f7152a448d084d6e593239cde9fae961beb6477fd994',
    AUTHENTICATION_COVERAGE: '28002b6f25afb061a284a863ce93c9de460cd9c2c25b33f952db7cf8c95b8404',
    NATIVE_CLIENT_PROVIDER_PREFIXES: '892b2d03771fa1ca2de8f939ba94ce5bad249e50a331265641a5d07e68812f4e',
    PAUSED_NATIVE_CLIENT: '49b6a121ce05bd818f2121241e1e5a9c4059af069dcbae949b707e3a3d583963',
    NATIVE_SERVICE_RECORD_SITES: 'b080adf128cb6a86e7f8892ec3174264d2a34d903420ef4d6446e8ddbd4aea56',
    OPTIMAL_AUTHENTICATION_COVERAGE: '2f457ef4be148d07d0db119f46d3b873eae74e8dffbdcf7f784ac0492f88f4a8',
    PENDING_PACKET_ACTIVATIONS: '604c43b98131a1d5275b842e43261c8599438d88539681deeb8d6fd85963a879',
    CLIENT_ACCESS_MONITOR: '8fc599cab1fc8b5120f77cb21cfe16b547df7b37fc4c50305caff5acbc65e5b1',
    ONLINE_AUTHENTICATION_COVERAGE: '6631d6d6714f9bcd10592f67cb4b52a00b892910ae1ce4bc796b0c092d1ce989',
    TWO_CLIENT_ACCESS_OBSERVATION: '5f0262f9761784f5ad9ec22f9f9db1a4420315b6f0c183e148e1d9aec67a4680',
    MULTIROUND_AUTHENTICATION_COVERAGE: '732dcdf2892e44a3f781a2670c7bbb390ae9748711292b5e2a22cf01991683a7',
    NATIVE_OVERLAP_PROJECTION: '0be24b40b0ca72d791e150233b14fd07fa1b39adb93e5e20b198953e483cb4c6',
    OVERLAPPING_PACKET_ARBITER: '761c237ddfd962349e686110bb53b0b51a19ed8897982ac417f19d4240de9792',
    BLOCKED_CLIENT_CONTINUATIONS: 'c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6',
    CLIENT_BODY_STOP_OBSERVER: '01bc8b20d403f34bfff11bb8b53c458dee14fd14488520844a3287792506c8f3',
    BLOCKED_CLIENT_PACKET_REPLAY: '15367d13e76cbdd9380f904d42b372c5ae39a9b361084702db6875a2502f332e',
    QUEUED_NATIVE_ACCESS: 'dc671f179ddf35bc579daa595f01d5c782ff6c238040240d673fbbe83aa0142d',
    STREAMING_FIFO_SCHEDULER: '19f17c6290d6644f1e462f72484e5fe2ff28cedc014e87a241c6baa4e5616552',
    QUEUED_AUTHENTICATION_VERDICT: 'e529fb7c7bdf8bd4d1af60f9e1f111e7a340d5d76cbd5055cd397198a548a6e4',
    READY_POLICY_COST: 'd06603423e7d3399267e3e6fa01ad3712b4941718c6c78dafd8326f00a85b1d9',
    READY_DELIVERY_SCHEDULER: '5e1e15596451cbbeeae5e49be98e84cb1a7427630e006b303cf2f37b22fd262a',
    NATIVE_PARTIAL_HANDSHAKE_STOP: 'f4cfedd36011593aaa2ed29714e9180066b272bef6e796586e8b61db1a32af10',
    PARTIAL_SESSION_CANCELLATION: '1eb3949f83f81944cecc6e70a532112f53e8d53b75628ebdea470241e1c8f94e',
    SNOW_LAST_RESPONSE_BYTE: 'bed334997be63ddfb179789d562d02f154dbfe9a5ba3f672d8572602be8c3e60',
    NATIVE_LAST_RESPONSE_BYTE: '5c048555b835d0bfdd255359c8986ade1891d89177b5604ec67da87a868a8478',
    FINAL_BYTE_CHOICE_COUPLING: 'b241f0ff2ab90c0b24e26f752b094ee25321511991eb7538fe3ab48d5a8811f5',
    APPLICATION_PREFIX_COUPLING: 'b676c584822cb5946132c21d93d5e5bf4961352580b0c87cd7a12f8e25a38473',
    FINAL_BYTE_PREFIX_CREDIT: 'b4dee2dc81445fa938745591a72c6cd91e6ab48142315d166ce19da5998618b6',
    PAIRED_SOCKET_PREFIX_PROJECTION: '56314da51856af23fb5728507a51990b5bcaa215743d159c5924b2b3ec4a302e',
    BRANCHING_PREFIX_RESERVATION: 'd93d59828280f2e9a5ed8c4502824a1ab9efabd95a078cd9375fa192b4d97961',
    PAIRED_RECEIPT_POLICY_LAW: 'edf259951cbd1f6cce9c32e442091d2cc43f56f645d7ddd0044fdf3f850c09bf',
    ONLINE_APPLICATION_PREFIX_DRIVER: '7f334154fe001caa869a22f7bf81519f5555733627813fca66082733cf1c7893',
    NATIVE_CONDITIONED_PREFIX: '623b47631a4231bfc181cd958e4222a4725c9a8afcc09249f9697d109b33b2a4',
    DIRECTED_SESSION_WIRE: '55e27b84d05c1b83ae4547ec50d4f24d6db73895c0f96e05547cb78a89b1a3cc',
    OBSERVED_FULL_BYTE_DRIVER: '6025bbcfec1ab54c5e19533780011c578461bea15e487e0293b7eaf4e89df38e',
    COMMITTED_TCP_READER: 'f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108',
    STOPPED_NATIVE_FRAGMENT_DRIVER: '5d7030cf8bfaa2e69f2d63e7e047c39a89a1f1720064f6e9c7bd7ab88e24df2e',
    STOPPED_COMMITTED_READER: '34795b1483093e063dc0adf5f91cf909ebc6b0e0f1948b86462c52a4b0609351',
    BOUNDED_COMMITTED_READER: 'a8c26ed8e6cdcc8769ef76a8c97595438834ed84fccce11a2471a32c3249f4c0',
    STOPPED_READER_SCHEDULE_LOSS: 'f8e9bb1754dc91a146d15842991f6d2c0aedcffd8458f9ba6cb8e6c6cdabc725',
    TOTAL_PUBLIC_RANK: 'f03940b8f2127348eda64ba65dc5abb575e11ac27970273e9efe345974f1a992',
    STOPPED_RING_SCHEDULE: 'e5954946018583154f1f762319df78afb1e2049b2e45a5492f3d4a35a914a9fd',
    GENERATED_RESPONDER_COMMIT: 'fe81874fc1f5cb8bcc3b3a901a6d06a5052ecd8690551c345ba184963e885f7e',
    TOTAL_RESPONDER_ENROLLMENT: 'bd18b8ca3afe36a4e44072e9138fd784d57670f46f992c27b429cc6856b5ae55',
    RECEIVED_BYTE_RECEIPT_BUDGET: '9c7afd02aa17b217865f24fb385823f3e02c79ffaa62eabe2d4fb629a83d807a',
    METERED_RECEIPT_BANK: '656e9a87085b5744a0ad0d49e8ba0b7840b409a9c10b3f522947f9668f967f4a',
    PUBLIC_RESPONSE_RECEIPT: 'b3ccc8c4e039f20c903efaf1dfa5dee79a31e7485c2611677390551e3ffcb8f3',
    IDEAL_RESPONDER_ORIGIN: 'e8c20159d57281a6a5ddb7d946b72e24eee83552745be66e2d8f1ccadc7d3713',
    JOINT_APPROVAL_GAME: '390722c1a184af8faa099d7a89a7f19cda17c15f3c0d7a2756f721d19d18f8d4',
    FIXED_ROUTE_APPROVAL_FRONTIER: '251df32df15b5856bcbff747f9cb5e9ccea163d55f4e45dc8abf90d7c5032f16',
    FIXED_ROUTE_ISSUED_SERVICE: '2a1e96f44b179f5679cab45654c3eac3bbe0586d5e7e3c8e6560244c93b580ad',
    TRANSPARENT_ISSUED_SERVICE: 'aa2e299163954983ccd8f500c0807e94f8b43a250b10f53b4ae94eebc62fd623',
    FORWARDED_OFFER_RECEIPT: '9e0d0e41342e6fe3bfa5d2d53665ca678f991b48cf99a4a93846635b2cd326fb',
    ISSUED_RESPONDER_APPLICATION: '758e837cf1c6fc781424ecd9509e02a8eaa5d4fb8f892c146b6f2b64fafbf30f',
    ISSUED_RESPONDER_FLIGHT: '16bbb4ec2ad9ea6a09304750da040f9c53c86f309eef48837571c1fb480c0bcf',
    CAUSAL_TCP_FLIGHT: '0f188aa017166c886dce27e6a8ce48f65fd1e9137e8108cbc95accc96b54f418',
    FEEDBACK_RESPONDER_READER: '12d6dc7d0243bad97026bdd183711aabcd1e180378e3e3ecf57e69d8ff1e378a',
    SINGLE_CHALLENGE_FORK: 'ea67a757be8328eaf91d4583c005ef59ccb37e9e1245d6009d464eddcc69385c',
    NATIVE_REFERENCE_APPROVAL: 'e11fe4de4cfbe815922ba02160d169d42b5ba24a532f0e607c211bbb1cc2faea',
    CAUSAL_IDEAL_SUBMISSION: 'ce64af7d63ca82545168e839aeb68dadbc2b6752d8dad9812dee5480ed691a09',
    NATIVE_REQUEST_QUEUE: 'da2536727c08e199ac5e812dcbe6543acc1bfa1350d251f25a7dac19f65839f2',
    CLIENT_APPROVAL_CLOCK: '8b7459ec276d0fb48d4fa34cc3de7f3c83a18c5d6980c32d8545e6347facee22',
    REQUEST_HEADER_SOURCE_VIEW: 'fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce',
    NATIVE_ENCODER_ACCESS: '93fb75a9e53f41a6e8146fb5082c700e614bdb95921f9948042969c32b1d220d',
    NATIVE_ATTESTATION_TIME: 'ff793dabf2609da03c93b49794d98e500e63e2308b3724d5ee03f10091a90067',
    STOPPED_PRIVATE_RECEIPT_HEADER: '9faba8a20802de0e4d635e6c6cad673567b3d7b8b28d3a58ebedfa228d0fa59d',
    ENCODER_HEADER_RESOLUTION: '415fd6cc4fe7a32e4f98f42859cdcd73cbc862207b7888e490a73a7ee4d32922',
    CLIENT_BUFFER_LIFETIME: '814be09af095726f81c10f5671c442b69f23861f31e0238295d406cf28777ad0',
    CAUSAL_ISSUED_APPLICATION: 'b2c37a4a170fe15cf1b5a3e447f6532cc3d3c42b81d22cc797e7391622f43234',
    ISSUED_MODEL_HANDLER: '725e896f3b168fc3f8d8228a7c18106a3e13bbe6e48313072d4f910b6d8ddd18',
    NATIVE_CLIENT_BUFFER_WIPE: 'dba43994a2fd3177fd436144aa1c79124bf8ef4b846ae47c63d875d6c957ea95',
    INTERLEAVED_ISSUED_APPLICATION: 'bd81d8f911e691e536085ee113248a5e6a63ce9e4cc3a595788bfeb80cbe5c0b',
    RETURNED_HEADER_BANK: 'd756b82018b0e7269bd34be6803e5701549bbfdc1541e5bb920277be0030d67c',
    ISSUED_HEADER_TRANSFER: '5269699926d0ab1701cea0b04713cb5612076e6d03a5aa1f0235c1899ed4005c',
    CANCELLED_CLIENT_RESPONSE_WIPE: '2381935a3056ab02edf137f64f48d8a8046a94be60d6dc63275b70b748715d0a',
    PUBLIC_ALLOCATION_HEADER: '173c1022064d036987e2ee10614b260aff51fc30392e617b722a12bcc4f1dd6f',
    ISSUED_EXECUTION_HISTORY: '664b5a7d2e85dd2b11b5fb7acb8cfd8ab55ee604a35448da67dfc31dfb1c27c9',
    REPEATED_HEADER_DEADLINE: '87a8dc1310b7622d8c75ed4d64d55e995f2f310876c7101847bd2395af96c769',
    RETURNED_PREFIX_OBSERVER: '4ee1e572641743d0d3870f03f92907de580c4ba5259faeaed1b26c25df20b98a',
    ATTESTED_SESSION: '56e248d91a24da4afd07a21d0522f7d3a3672d44babc4bfb23f06abc335a36a6',
    SESSION_BUILD: 'fd7c0a661c027a5dd460f3864740f6c44b371694f6df8c2df5b874f8e4b573af',
    SESSION_FRAMES: '492032405a1310a91fe9547fb9eb13362527f459571cb15e5c1c8ef253ea952f',
    CLOCK_WINDOW: '1757cc5406332cac8386b99f131017fc40f87e1134ef7d0a74ee881c4ffe3dd2',
    OBSERVED_CLIENT: 'bedf6cc94100aebb7de7a946e4ec0e6c9ae11e1a4f5459a1e489fa7117dc4627',
    RESPONDER_OWNER: '84c63443adbed364015d359bc54af3e5614e7175addfb1c05ea55eaabdc0db5b',
    CLIENT_SECOND: '38a1946f06c63320d1d995bc837c3da4dbfb1a847c352d511166d35c701c27d3',
    CLIENT_APPLICATION_VERDICT: 'bb1dd507a57e50a743987d2200de329e055b74a5e1feae7bd358898537d14216',
    CLIENT_APPLICATION_SOURCE: '1841c3e0f9387393e536189b0b8d1907391a8ff56015b89a5207b6c4ab389423',
    CLIENT_RESPONSE_OPEN: 'ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828',
    TRANSCRIPT_KERNEL: '35e1027157bbeedf9561f74990897b30980df71779ff3552362ccae3dc25e468',
    RESPONSE_DIGEST: '924e20a68823777872e8d881a3bdb5b458c4996539fb43ce633e935b803edb55',
    SERVICE_RECEIPT: '29ac74ba5b2b616deb1e8693868eb4866f9eba6dee4ec11ca8d217d4fa4e5da5',
    SECOND_FLIGHT_INGRESS: '514166ee0f0e7ea465e8fa4f4f723858f1881d4273a5dac2bb511678dd6c78d6',
    FIRST_FLIGHT_VERDICT: 'fcd389e2b7d82e169a2f3445a8a6ecb3ee41441edcd3d804d939c38fd71e346d',
    FIRST_FLIGHT_CLIENT: 'fb144f445ddbb7bc9cd7af16598552e736fc646d0582545c61fdfd8841a67ddc',
    FIRST_FLIGHT_RESPONDER: '2065faa4316873920a9b6b9bc89000b634f550e48ac067ab6b4f9e4e7deac1d5',
    FIRST_FLIGHT_RECV: '99915bea19b00228d4dae0b0e900f12070a746d35fda81b0ba1b8b31488f2f4b',
    FLIGHT_STREAM: '5a614e0fd025623776ca406188e250142391c162e20385d15f45795314201303',
    FLIGHT_HISTORY: 'b9d0ceb34064cf12a7164e487ce4ac5272affc8b75d269c556df73e4a0ddb943',
    QUERY_DRIVER: 'ccc763ce1b36ae09b8f0bb7824bb48aa03a98eade48e956aa6b626a9d81375e2',
    INTEGRATION: '17b34bdae610c2160eb8418f62cbf1afd6fc345b59326d39a3b0863dd74bf1ec',
    ACCEPTED_REQUEST: '096453ae6bbce6ec342ece31d189edbb659c1d11e7c627ea10a56cadab896ab9',
    X25519: '5c6a6352d084649ab544953c41db395622260420695140a1ad34b6da4c2320db',
    WRITER: '3d2bd949195dc3eee783fbfec13b37c60beb34a0195f9912ae9ea738394b4226',
    STANDARD_WRITER: '48951a7828a9d519c60e1d570385125b3d36a2774df2dbf4ed05564ffd7df814',
    AGREEMENT: 'e4ad4e973822b9cda442471c6bd012ab02102448d7bc2c2f119c36b3bc4c9f5c',
    RESPONDER_CALLER_SEPARATION: '7e87df0d5caad8392217676a32505d89c9d146bd4695fbf86371850fff1f9ed6',
    SERVICE_CONSTRUCTOR_PROFILE_TRANSFER: '762e58e3722ba32184865311ac8e994f3c7a640bd5d4b70716a6a4f2ae5ce123',
    CONSTRUCTOR: '3716fab309b8440d0227e0928bc87b1b091554912aa1498865ad110a36768102',
    SHA384_PRIMITIVES: '0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb',
    SHA384: '37ce2ccfeb398a07f9e0561cdc549f0bbe9e9dcff2a74bc79d35e03942ed1869',
    P384_DISPATCH: '5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b',
    P384_SCALARS: '5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998',
    P384_IMPORT: '3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c',
    P384_REMAINDER: '8d860770380acaae403a68550b21ce8e8ca3bada400b17743ece44a878f3f4f5',
    P384_ORDER: '155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882',
    COSE_SIGNATURE: '9ed63a91859f261ac2909dbab3416c07b6a71b2e91be935c2f87758296321b31',
    P384_CALLER_WIDTH: '1c393709f1658a0084bc92f29ce3fea8610a0a3485ce0d1f134edcfac0903908',
    P384_VERDICT: '7745a0914976ed1114d6b18e00a9ed658024f9889ee3083ce2fa95a25065de9d',
    P384_INVERSE: 'd91f4ebad7a471d4146266d43d1ebe5c998e5ad4fb950f4dbcbf239f6239d249',
    P384_PRODUCTS: '00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9',
    P384_AFFINE_VERDICT: '8092af2e9c05a0df40f83b8dabf0daabf5415da2a0d3ba4f4f7d170569f92ba3',
    P384_AFFINE: '4ba386e34a3eb2fee7a154aad486102cf45400ca75d3a0f5b41792d154a977f7',
    CERTIFIED_SIGNING_GAME: 'c648880745b0fc772899801cbb1e341ecba60dd182dc455cd407e12d377980ec',
    SIGNING_REGISTRY_BUDGET: '7bb12a7092f14b77b84cc42054d18e78cf17e4aae44ecdc55fa0dfd8b7bd68f2',
    ONLINE_SIGNING_ADAPTER: '5941efe56e1c7afd50decc76f3b1845164ded4ca8da3aa0d3ab01fa0b3a970af',
    INCREMENTAL_SIGNING_MONITOR: '5d89f29a052d175850a882f4f35997b705c5a8f5aca30aaa205ad0e50f455a84',
    SIGNING_KEY_IDENTITY: '3b7b724437399c4e5ffeb01e5e910f753f7c5e315a088d9c6cb65587447e01b3',
    MONITORED_SIGNING_CALLBACK: '3b17dd7d0c9a9e7c34da0d69d84e2633ef49e2a36fb77c914ba6f5c2dadf4198',
    SIGNING_CAPACITY_BOUND: '01227f1551745d94196292b9ced856786d5e8b4ffa248d57e45cfddf00a40e33',
    SIGNING_REGISTRY_PATTERN: '149ccd09b5b3d050ed609d4a2eb179482acd6401274a230122ebcbd6a8430095',
    RECEIPT_OWNER_ADVANTAGE: '7bf1b71ca176dbe237dae592823929c302c8f6aba8add20bbd26f9cfc7aa067e',
    RECEIPT_OWNER_SIGNING: '924a728a123f3670749a7f3eebc414be42ca7848bb2db6ee6053a096e7e14952',
    APPROVAL_QUERY_ORIGIN: 'b0d17074a17f713dfdb5c179b3fab44c72704dc53e1090925c61940c1c8e61e5',
    OFFER_VERIFY_QUERIES: '9d3fcedc295a56ba2e5d2d1cee3207a3bdd574ea67080352af2d5770357582b1',
    OFFER_VERIFY_BUDGET: 'c3c96cee7ffb9c467198aa5d7c8441084f33d747fef61908754bb24611a44793',
    OFFER_SIGNING_REDUCTION: '08108b83dfca01596da2e7d672fc4d69be42e830fa69dad3ad3044f18f371f0a',
    OFFER_SIGNING_HISTORY: '513a411402c5d6242e2a76793fcc61e869f573dac3b78161b17e3e60778e6d95',
    CLIENT_CERTIFICATES: 'c417ed2135c56a46c00cf7192adf2206b1fe99bdbcbc5467f240b19ab9b6f1bc',
    P384_WNAF: '51a664ca145303a32a4e1004a218267f711d01d29e4197bc70df4d5d935dcb5c',
    P384_MONT_PRODUCT: 'd429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e',
    P384_MONT_ENCODE: '718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f',
    P384_MONT_DECODE: '5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57',
    P384_ACCUMULATOR_ERRORS: 'fce8b646c427eff3c50080baa3f0ea720442cfe3190793b5bfb940d24ae12328',
    P384_ADD_ERRORS: '48a315088d19f4d13a4c134b65a8f03e54784193a3ea31306abb94d86dd6fa07',
    P384_POINT_ADD: '4b568c77d9e6d40ef81f227e4187cad35572ddf5124f479c2cb8b6be7057909e',
    P384_POINT_DOUBLE: '2225ad9eaf1e1999411531f838cc33c9ee63c7ed702d7d61c874e2128259f7af',
    P384_MONT_CONTEXT: '1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5',
    P384_MONT_SHORT: 'ca542d62e29796e865a7e12801dc7bea69a54bc5147835d219c2b7b6a3577a09',
    P384_FIELD_SHIFT: 'e3e7ec654563077fa07f52b03c8e6d54017bef4750c7a6aa0682f2b73d0c19b3',
    P384_FIELD_HALF: 'e4ae35106a9420a543b05c6f9da1b6939a78976c4fd047bf38079119373cffa8',
    P384_FIELD_SUB: '6ad27745e93e8488d4852e58e7044d3af7193bbec6492a215d8e7049164df1dc',
    P384_FIELD_ADD: 'af9ab7a55642882a393cfdfc10d737dec0f1ac6c9deb4f29e373cdfbd8044912',
    P384_SCALAR_FLAGS: '8c49853348dfb5b71332ddc14085a25f15558457ec659f015de8782bafa7d830',
    P384_SEC1: 'fa040bc8684eb4604854bf2d90a33d8ac30fde22b801e1a13a99f801b688caa4',
    P384_SQRT_POWER: 'fa2b5042f1c6d168af01141fc8fdd8e43132275ce4d87790da9513e2e98bdcd9',
    P384_COMPRESSED: '80b1f99889a93c54d54d1a5903c7ac082c7a912870db310f9a99353ae4a1f1e6',
    P384_SET_AFFINE: '9fcae6ed7053477daeeaa652edc1957c2e0b438b0e5886cedd9ef0a206610eca',
    P384_KEY_CHECK: 'bf90846ca177c06f9ab8a8f821062f399d4359f1edab448ce83bcb094dc15470',
    P384_KEY_COPY: '216cfa137fbdf91320aba9b2c87312ec10d3dad38cbb79ae93ff3c756cb5d557',
    P384_KEY_FILTER: '2aa967ab326418eac1388357a4c175299c17c1a6a12a98cd2f8aa9b1a433fde9',
    P384_KEY_OCTETS: '8316c4f95bbed6073d812d8800f1a1fca1a542c9bc1fcd4e4581676ccb313cb5',
    P384_WIRE_EQUATION: 'b2e0f51c6aa57c0217347d8877cf81a6fae75bb206ee50b1dced303bc78be125',
    P384_EQUATION: 'b45e4e97b2b03bdcd22dd6a5e9716c85a53c76ef325f634a3a4af0f97d382f6a',
    P384_FIELD_INVERSION: '05fb49a60071a37f1a5f4b4dffe2964850c287f3f5e31ac3ccb04749e2051da1',
    P384_BATCH_AFFINE: '201067ea5210f0f18f2d5aca2c07d5ad24ebe9eb0bfea10b0cdf80e616a6fa31',
    P384_BLIND_CALLER: 'db8b4abd1ab243273fd38bbfffb127f5a90b568935792f48a1b28211a1783d1c',
    P384_CTR_DEVICE_FALLBACK: '5f2e728a0c10797964ce39913b5f990d04884d17c209b1ae1440c6eab1d2a67a',
    P384_CTR_PRIMARY_SOURCE: '1e5b5765a0b6880acc332eaf1764947eaf5d1dc71dd3f1b637bfe9f27b164c78',
    P384_CTR_PARENT_SEED: 'f0c93043c36ac8330aaf749005a454eb87ec70a4519a5ab420d4ff0ceeca66bd',
    P384_CTR_INSTANTIATION: 'ea8220ad9515dd64a70a1a097d6a227985d1c08cf09304198ce7160d1e519b61',
    P384_RESEED_SCALAR_CONTINUITY: 'fab7a3ddd993b168c371a02ecdfc5fa101ba5e12664f3186258133791f53997a',
    P384_DRBG_CTR_STREAM: '3852c0396362cda1257348cd00fef86a32132421329a25bfe94f7bcd109541b3',
    P384_RESEED_AES_PHYSICAL: 'c4c5d1ee42844cf84e6f7a8bf0bdc8f5be6632e7785d945f86f55d1db54f59dd',
    P384_CTR_POST_RESEED: '3017a113256eb528886d7c6adef11a75036a68dfb651cd0c6dd3074700119bd4',
    P384_CTR_RESEED_TRANSITION: 'a6ff86efa8b18bc21a578ca955dafd8818f8baf73d37a9557e25012c67d11bd0',
    P384_CTR_FIRST_RETURN: '80da3a553376b9b7c506891f4cb1602cab9dd2e3217769e87339475ef7dddc4a',
    P384_CTR_REKEY_LAW: 'f2fd8006a2228d2fa6b119cb0f295a441a82343115ba42168503c7f0a0aec8b2',
    P384_CTR_BLOCK_STATE: 'f13c60c0106fb8b769027792d3a9036c007d3f2640417e959ac3a96eaf96bc9a',
    P384_RETAINED_DRAW: '53f41aae60767e032b07550bef8801b4361651349656e94cff70f5eaa669c1af',
    P384_BLINDING_RESERVE: '85eb23547a343fc0a19c2e58d374477a0f361908b659f5cb2ad19ffc10eadbc0',
    P384_PRIVATE_BLINDING: '9c7314c064a994fb770dbb5fb6260b7c72f1345b882aaff6e9f76c56d936159d',
    P384_COMBINATION: '03532f0f970a57d8874d64e1c9f9df7b3cb19c8f5ac57452e1b3d8bda069ff40',
    P384_NATIVE_CONTRACT: '446869b47dff461516bbfa13fc745e1628257191744522e023300b34e2b495d3',
    P384_DIGEST_LIFETIME: '033ee4b11a20e0b73749ee2c4050926f63af29588e7fa60be191dd4f7cbbd518',
    P384_SIGNATURE_INPUT: '0e9163ccb4c4c55a6e8771cb1f2ba7b120f67184159596819bfb8207802ef70a',
    P384_CONTEXT_POOL: '0d6d4586db378f9237b0f2fb1e43115106d32cc91cdd98ee3b13324e6d05fffd',
    P384_BLIND_GROWTH: 'aa74ef4c1893559fa6ca093a82ada2b17320fca246a5d528457f097acf694af0',
    P384_BLIND_STORAGE: 'a2fda587a87c0d225223aa0d59402460882cdc93841e9cdc287023a3300f560d',
    P384_POINT_BLIND: '3b2b1f8d1536f78efcd6eb7ed195632f9b0eeaeccdbb2f241afa2ee809a7ad02',
    P384_POINT_MUL: '70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e',
    P384_WINDOW: 'bfcd6716eb518d782d101b9a1660bff13aa047e2dcae7430912eb046c73a542e',
    P384_WIDE: '711d7983da6dcf6754ddf7a38df0455e07b290dc1d0bf2ca6a0f4d662cdf173e',
    RUST_EVP: '6ba52cd312298c064c3f1ae5b469f8c0ee9c31b3009ce02c78dd1a54eae86ec1',
    HKDF: 'f397565f787d5c8040c6c07b734de5a89247612b399898c534396c19d3be7be8',
}


def check_image_report(service, shared, expected, label, *, sort_keys=False):
    if 'elf_sha256' in shared:
        raise ValueError(f'{label} shared report supplies its own service image')
    raw = (json.dumps({'elf_sha256': service, **shared}, indent=2, sort_keys=sort_keys) + '\n').encode()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f'{label} differs from the selected image report')


def selected_accepted_socket(name, service, evidence):
    record, frame = evidence[ACCEPTED_SOCKET], evidence[RESPONSE_FRAME]
    refs = record['source_inputs_sha256']
    caller_source = 'tee/nitro/src/bin/service.rs'
    if (refs[LIFECYCLE] != RECEIPTS[LIFECYCLE] or refs[RESPONSE_FRAME] != RECEIPTS[RESPONSE_FRAME]
            or refs[caller_source] != evidence[LIFECYCLE]['sources'][caller_source]
            or refs[RESPONSE_FRAME] != evidence[TRANSPORT]['source_inputs_sha256'][RESPONSE_FRAME]):
        raise ValueError('accepted socket selects different lifecycle, worker or frame proofs')
    matches = [row for row in record['images'] if row['image'] == service]
    prior = frame['images'][name]
    if len(matches) != 1 or prior['elf_sha256'] != service:
        raise ValueError('accepted socket lacks a unique report for the selected service')
    check_image_report(service, frame['common_machine_replay'], prior['machine_report_sha256'], 'response frame machine')
    check_image_report(service, {'profiles': prior['socket_observations']},
                       prior['socket_report_sha256'], 'response frame socket')
    row = matches[0]
    accept, session, worker = (row['machine'][key] for key in ('accept', 'session', 'worker'))
    sites = {key: worker[key] for key in ('request_reader', 'response_writer', 'receipt_reader')}
    if (accept != {'syscall': 242, 'flags': 0x80000, 'address_bytes': 16, 'result_fd_offset': 4}
            or (session['stream'], session['cancel_fd'], worker['endpoint_spill']) != ('0x10298', '0x1029c', '0x138')
            or sites != {'request_reader': '0xb05c8c', 'response_writer': '0xb05d28', 'receipt_reader': '0xb05d6c'}
            or worker['unclassified_store_sites'] != 0):
        raise ValueError('accepted socket descriptor or application call sites disagree')
    expected = {(cpu, listener, size, limited) for cpu in ('max', 'cortex-a53') for listener in (0, 1)
                for size, limited in ((26, False), (48, False), (61466, False), (61466, True))}
    observed = set()
    for obs in row['vectors']:
        n, limited, sent = obs['payload'], obs['limited_socket'], obs['send_returns']
        observed.add((obs['cpu'], obs['selected_listener'], n, limited))
        events = ['accept4', 'recvfrom', 'recvfrom'] + ['sendto'] * len(sent)
        if not limited:
            events.extend(('recvfrom', 'recvfrom'))
        if (type(limited) is not bool or obs['events'] != events
                or min(obs['accepted_fd'], obs['listener_fd']) < 0
                or obs['accepted_fd'] == obs['listener_fd'] or obs['decoy_bytes'] != 0
                or obs['peer_bytes'] != sum(max(0, count) for count in sent)
                or obs['recv_returns'] != ([4, 35] if limited else [4, 35, 4, 32])
                or (not limited and sent != [4, n])
                or (limited and not (len(sent) >= 3 and sent[0] == 4 and 0 < sent[1] < n and sent[-1] == -1))):
            raise ValueError('accepted socket observer contradicts the selected peer, receipt or partial write')
    if observed != expected or len(row['vectors']) != len(expected):
        raise ValueError('accepted socket observer cases are incomplete')
    return {**sites, 'accept_syscall': accept['syscall'], 'observer_cases': len(observed),
            'profile_row_sha256': hashlib.sha256(gate.canonical(row)).hexdigest(),
            'frame_machine_report_sha256': prior['machine_report_sha256'],
            'frame_socket_report_sha256': prior['socket_report_sha256'],
            'scope': 'Same owned local descriptor on the ordinary Linux accept4 path. '
                     'QEMU observers use AF_UNIX sockets. Remote peer identity requires separate evidence.'}


def selected_worker_cancellation(service, worker, evidence):
    record = evidence[WORKER_CANCELLATION]
    images = [item for item in record['images'] if item['elf_sha256'] == service]
    if record['parent_evidence_sha256'] != RECEIPTS[WORKER_TEARDOWN] or len(images) != 1:
        raise ValueError('worker cancellation selects a different teardown or image')
    row = images[0]
    native = row['common_native_result']
    if (row['linked']['close']['sha256'] != worker['symbols']['close']
            or row['solvers'] != ['z3', 'bitwuzla']
            or native['pending_close']['socket_close_syscalls'] != 0
            or native['pending_close']['callee'] != '__pthread_exit'
            or native['last_thread']['request_status'] != 0
            or native['last_thread']['exit_request'] != 'exit_group(0)'
            or set(record['observer']['false_propositions']) !=
               {'zero status guarantees completed close', 'published status implies peer EOF'}):
        raise ValueError('worker cancellation changes the connected close, observed status or peer boundary')
    return {'proof_sha256': RECEIPTS[WORKER_CANCELLATION], 'conditional_last_thread_status': 0,
            'pending_close_syscalls': 0, 'requires_pending_state_at_connected_close': True}


EPOCH_SCOPE = {'arch_alias_horizon': 'after removal supplying the singleton batch until pre-handoff '
                       'cut',
 'candidate': 'ledger::check',
 'checks_each_byte_and_stopped_prefix': True,
 'deployment_safe_reassignment': False,
 'duplicate_pfns_share_clear': True,
 'hold_theorem': 'ledger::hold_without_clear',
 'number_of_va_pages': [2, 3],
 'observed_cancellation_or_reallocation': False,
 'page_bytes': 4096,
 'physical_erasure': False,
 'requires_actual_milestones_and_complete_inventory': True,
 'requires_all_alias_model_premises': True,
 'requires_separate_other_epoch_material_disposition': True,
 'requires_separate_other_vmid_privileged_and_dma_custody': True,
 'retired_bytes': 8168,
 'theorem': 'alias::release_at_cut',
 'user_va_bits': 39,
 'witness': 'alias::parked_witness'}
EPOCH_CONTROLS = ['omit_partial_last_page',
 'credit_surviving_reference',
 'credit_clear_entry',
 'accept_different_pfn',
 'allow_same_va_to_hide_another_retired_frame',
 'accept_wrong_lease',
 'ignore_unknown_suffix',
 'ignore_foreign_rewrite',
 'watch_only_first_alias',
 'release_without_external_access_conditions']
EPOCH_VERIFIED = 24
EPOCH_VECTORS = {'accepted': 768,
 'minimum_edge_bytes': 8,
 'rejected_variations': 13824,
 'stopped_before_completion': 9202,
 'three_page_alignments': 254,
 'two_page_alignments': 2}

CUSTODY_SCOPE = {'arbitrary_stops': 'book::every_prefix',
 'complete_active_workers_and_frames_required': True,
 'deployed_worker_history_observed': False,
 'eventual_disposition': False,
 'executable_guard': 'guard::check',
 'failed_operations_preserve_book': True,
 'foreign_live_epoch_blocks_shared_pfn': True,
 'generation_is_common_allocation_position': True,
 'generation_lineage': 'book::exact_incarnation',
 'generation_monotonicity': 'book::monotone',
 'joint_disposal_of_concurrently_shared_frame': False,
 'non_replay': 'book::cannot_replay',
 'owner_and_generation_from_enrollment': True,
 'per_byte': 'book::transfer_byte',
 'physical_erasure': False,
 'pre_handoff_stage1_horizon_only': True,
 'requires_faithful_cuts_and_external_custody': True,
 'requires_other_private_material_disposition': True,
 'safe_deployment_reassignment': False,
 'snapshot_correspondence': 'guard::corresponds',
 'state_machine': 'book::step',
 'subsequent_principal': 'book::next_owner',
 'temporal_exclusion': 'replay::timed_exclusion',
 'two_cpu_existence': 'guard::quiet_witness',
 'whole_original_interval_qualified': True}
CUSTODY_CONTROLS = ['transfer_despite_foreign_pin',
 'revive_retired_epoch_identifier',
 'retain_old_owner_on_handoff',
 'record_clear_as_allocation_generation',
 'allow_admission_by_another_principal',
 'miss_intermediate_generation_before_source',
 'fail_to_consume_granted_epoch',
 'ignore_foreign_worker_in_executable_guard',
 'certify_earlier_cut_using_future',
 'accept_previous_allocation_to_wrong_owner']
CUSTODY_VERIFIED = 50
CUSTODY_VECTORS = {'accepted_epoch_guards': 1536,
 'foreign_pin_or_stopped_cut_rejected': 7668,
 'old_native_grant_stale_on_later_tape': 512,
 'rejected_identity_or_claim_variations': 3584,
 'successive_generations_same_numeric_lease': 512}

PUBLIC_RETURN_WORD_SCOPE = {'custody_clear_requires_faithful_observations_and_inventory': True,
 'custody_grant': 'slot::release_of_word_byte',
 'deployment_reassignment': False,
 'first_exit_hold': 'slot::cannot_transfer_at_first_exit',
 'horizon': 'first exit_group(0) entry',
 'live_worker_observed': False,
 'physical_erasure': False,
 'requires_ordinary_model_response_seal': True,
 'requires_qualified_pending_close': True,
 'retained_secret_established': False,
 'value_class': 'public linked return address'}


REUSED_CLEAR_SCOPE = {'arbitrary_initial_frame_contents_at_clear_entry': True,
 'eventual_reallocation': False,
 'every_completed_zva_prefix': True,
 'horizon': 'return to the original anonymous fault after __cpu_clear_user_page',
 'observed_deployed_disposal': False,
 'original_resident_pte_to_reallocated_frame_clear_return': True,
 'physical_erasure': False,
 'private_value_survival': False,
 'publication_in_this_trace': False,
 'requires_architectural_dc_zva_effect': True,
 'requires_no_intervening_data_writes_for_known_word_before_clear': True,
 'requires_same_hot_head_cpu_zone_and_migration_type': True,
 'requires_separated_metadata_and_faithful_temporal_cuts': True,
 'requires_stable_ordinary_final_reference_singleton_local_batch': True,
 'return_before_pte_publication': True,
 'whole_interval_disposition': False,
 'word_page_selected_by_original_worker_sp': True}
REUSED_CLEAR_TRACES = [{'active_lru': False,
  'initial_refs': 'one',
  'native_metadata_stores': 91,
  'percpu_inserted': True,
  'same_frame_returned': True,
  'steps': 726},
 {'active_lru': True,
  'initial_refs': 'one',
  'native_metadata_stores': 94,
  'percpu_inserted': True,
  'same_frame_returned': True,
  'steps': 737}]


RETIRED_BYTE_SCOPE = {'exact_stopped_virtual_byte_count': True,
 'frame_bytes': 4096,
 'interval_bytes': 8168,
 'native_successor_publication': False,
 'observed_cancellation_interleaving': False,
 'partial_last_frame_can_cover_all_retired_bytes': True,
 'physical_erasure': False,
 'requires_authenticated_incarnations_and_current_exclusive_ownership': True,
 'requires_complete_original_page_inventory': True,
 'requires_per_frame_zeroing_and_no_intervening_writes': True,
 'safe_reassignment_of_whole_frames': False}
RETIRED_BYTE_VECTORS = {'full_interval_before_whole_last_page': 255,
 'three_page_alignments': 254,
 'two_page_alignments': 2,
 'unqualified_page_checks': 5362}

BYTE_CUSTODY_VERIFIED = 68
BYTE_CUSTODY_SCOPE = {'deployed_cancellation_or_disposal_observed': False,
 'frame_bytes': 4096,
 'frame_memory_indexed_by_physical_frame_and_offset': True,
 'idle_successor_horizon_ends_at_reached_enrollment_or_transfer_on_frame': True,
 'interval_bytes': 8168,
 'later_numeric_lease_does_not_revive_report': True,
 'matching_write_reallocation_final_reference_or_outside_access_revokes_old_report': True,
 'native_successor_publication': False,
 'physical_erasure': False,
 'requires_faithful_complete_event_history_and_physical_frame_effects': True,
 'requires_origin_inventory_exclusive_ownership_alias_and_dma_controls': True,
 'unknown_event_revokes_all_reports': True,
 'zero_at_authorized_grant_derived_from_earlier_clear': True}
BYTE_CUSTODY_VECTORS = {'overlapping_origin_revocations': 1024,
 'partial_certificates': 512,
 'recycled_pfn_and_lease': 2048,
 'stopped_schedules': 14336}
BYTE_CUSTODY_THEOREMS = ['retained',
 'still_credited',
 'split',
 'remaining',
 'grant_snapshot',
 'grant_interval_zero',
 'idle_after_grant',
 'idle_trace',
 'from_clear_through_idle']
BYTE_CUSTODY_CONTROLS = ['keep_written_frame',
 'confine_unknown_event_to_named_frame',
 'lose_completed_clear_effect',
 'allow_overlapping_enrollment_during_idle']

STOPPED_ENCLAVE_SCOPE = {'all_copy_inventory_external': True,
 'arbitrary_interruption_prefixes': True,
 'deployment_population_verified': False,
 'eventual_disposition_required': False,
 'outer_cut': 'original service reaped by PID1; worker status independent',
 'outstanding_aliases_require_acknowledgment': True,
 'platform_disposition_external': True,
 'platform_freeze_separate_from_stop': True,
 'service_cut': 'exact original worker reaped by service supervisor under A-WAIT',
 'source_and_destination_pins': True}
STOPPED_ENCLAVE_STRICT_THEOREMS = ['one_step',
 'prefixes',
 'paired_ticket',
 'permanently_released',
 'two_parent_cuts',
 'actual_reap_history',
 'protected_pause',
 'ineffective_stop',
 'delayed_transfer_witness',
 'pending_blocks_disposition',
 'one_alias_ack_is_local']
STOPPED_ENCLAVE_SEMANTIC_CONTROLS = ['outer_wait_certifies_worker',
 'request_retires_alias',
 'omit_destination_pin',
 'discard_late_write',
 'release_with_accepted_dma']


CPU_COMPLETION_SCOPE = {'all_eligible_cpus_required': True,
 'complete_deployment_cpu_roster_observed': False,
 'cpu_alias_only': True,
 'full_platform_disposition': False,
 'hardware_tlb_effect_assumed': True,
 'must_retire_final_isb': True,
 'no_refill_required': True,
 'pending_dma_preserved': True,
 'per_cpu_same_rollover_invocation': True,
 'remote_tlbi_instruction': False}
CPU_COMPLETION_THEOREMS = ['actual_sequence',
 'interrupted_last_cpu',
 'finish_cut',
 'one_native_step',
 'every_cut',
 'widen',
 'part_history',
 'completed_provenance',
 'all_prior_instructions',
 'no_retained_cpu_translation',
 'cpu_ack_to_custody']
CPU_COMPLETION_CONTROLS = ['clear_counted_as_complete',
 'tlbi_issue_counted_as_complete',
 'prior_rollover_accepted',
 'different_invocation_accepted',
 'discard_old_bit',
 'credit_cpu_zero_for_all']


def selected_completed_cpu_epoch_invalidation(name, service, evidence):
    item = evidence[COMPLETED_CPU_EPOCH_INVALIDATION]
    parents = (GUEST_WORKER_CONTEXT_SWITCH, RETIRED_FRAME_TRANSLATIONS, STOPPED_ENCLAVE_EPOCH_CUSTODY, EIF_BOOTSTRAP_IDENTITY)
    switch, translations, custody, boot = (evidence[p] for p in parents)
    native = item['native']
    modules = {'proof/retired-frame-translations/translations.rs': translations['article_sha256']['translations.rs'],
               'proof/stopped-enclave-epoch-custody/custody.rs': custody['article_sha256']['custody.rs']}
    if (item['schema'] != 'completed-cpu-epoch-invalidation/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['parent_modules_sha256'] != modules
            or item['service_sha256'] != custody['service_sha256']
            or not (item['service_sha256'][name] == service == switch['profiles'][name]['service_sha256'])
            or not (item['kernel_sha256'] == translations['kernel_sha256'] == switch['kernel_sha256'] == boot['components']['kernel']['sha256'])
            or not (item['init_sha256'] == custody['init_sha256'] == boot['components']['init']['sha256'])
            or not (item['tools_sha256'] == custody['tools_sha256'] == translations['tools_sha256'])
            or (item['strict_verified'], item['new_theorems']) != (34, CPU_COMPLETION_THEOREMS)
            or item['semantic_controls'] != CPU_COMPLETION_CONTROLS
            or item['native_controls'] != ['omit_vmalle1', 'invert_old_bit_gate']
            or native['spans']['selected_call_and_tail']['offset'] != int(switch['control']['test_and_clear_call'],16)
            or native['spans']['test_and_clear_bit']['bytes'] != 56 or native['spans']['selected_call_and_tail']['bytes'] != 32
            or native['barrier_cuts'] != [0x1c2e4,0x1c2e8,0x1c2f4,0x1c2f8]
            or native['armed_tail'] != list(range(0x6faee0,0x6faef0,4)) + list(range(0x1c2e0,0x1c2fc,4))
            or not (native['cpu_ids'] == 128 == switch['control']['possible_cpu_limit'])
            or (native['runs'], native['armed'], native['unarmed']) != (2048,1024,1024)
            or gate.canonical(item['scope']) != gate.canonical(CPU_COMPLETION_SCOPE)):
        raise ValueError('completed CPU invalidation differs from its selected kernel, CPU or custody scope')
    return {'proof_sha256': RECEIPTS[COMPLETED_CPU_EPOCH_INVALIDATION], 'kernel_sha256': item['kernel_sha256'],
            'service_sha256': service, 'strict_verified': 34, 'scope': item['scope']}


def selected_stopped_enclave_epoch_custody(name, service, evidence):
    item = evidence[STOPPED_ENCLAVE_EPOCH_CUSTODY]
    parents = (LIFECYCLE, BOOTSTRAP_PID1, EIF_BOOTSTRAP_IDENTITY, INTERLEAVED_EPOCH_CUSTODY, RETIRED_BYTE_CUSTODY)
    lifecycle, pid1, eif, interleaved, retired = (evidence[p] for p in parents)
    ctrl = lifecycle['each_image']['symbols']['controller']
    native = item['native']
    if (item['schema'] != 'stopped-enclave-epoch-custody/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['sources_sha256'] != lifecycle['sources']
            or not (item['service_sha256'] == lifecycle['elf_sha256'] == pid1['service_sha256'])
            or not (item['service_sha256'][name] == service == interleaved['profiles'][name]['service_sha256']
                    == retired['profiles'][name]['service_sha256'])
            or not (item['init_sha256'] == pid1['init']['sha256'] == eif['components']['init']['sha256'])
            or not (item['tools_sha256'] == pid1['verus_tools_sha256'] == retired['tools_sha256'])
            or native['controller'] != [int(ctrl['pc'],16), ctrl['size'], ctrl['sha256']]
            or native['pid1_wait'] != [0x4106d4, 104, 'fc9604af900f50fb706e70655344a1b6ec17d198b12741d5b4558e30e3bde774']
            or native['fixture']['pid1'] != ['exact_service_then_status','wait_again','wait_error']
            or native['fixture']['service'] != ['exact_worker_then_poweroff','kill_then_poweroff','kill_then_poweroff',
                                               'retry','retry','kill_then_poweroff','kill_then_poweroff']
            or native['branch_controls'] != ['invert_inner_pid_equality','invert_outer_pid_equality']
            or item['strict_theorems'] != STOPPED_ENCLAVE_STRICT_THEOREMS
            or item['semantic_controls'] != STOPPED_ENCLAVE_SEMANTIC_CONTROLS
            or gate.canonical(item['scope']) != gate.canonical(STOPPED_ENCLAVE_SCOPE)):
        raise ValueError('stopped enclave custody differs from the selected wait cuts or platform scope')
    return {'proof_sha256': RECEIPTS[STOPPED_ENCLAVE_EPOCH_CUSTODY], 'service_sha256': service,
            'init_sha256': item['init_sha256'], 'strict_theorems': len(item['strict_theorems']), 'scope': item['scope']}


def selected_retired_byte_custody(name,service,evidence):
    item=evidence[RETIRED_BYTE_CUSTODY]
    interval=evidence[RETIRED_INTERVAL_COVERAGE]
    custody=evidence[INTERLEAVED_EPOCH_CUSTODY]
    profile=item['profiles'][name]
    parents=(INTERLEAVED_EPOCH_CUSTODY,RETIRED_INTERVAL_COVERAGE)
    if (item['schema']!='retired-byte-custody-v1'
            or item['parents_sha256']!={p:RECEIPTS[p] for p in parents}
            or not (item['kernel_sha256']==interval['kernel_sha256']==custody['kernel_sha256'])
            or not (gate.canonical(profile)==gate.canonical(interval['profiles'][name])==gate.canonical(custody['profiles'][name]))
            or profile['service_sha256']!=service
            or profile['retired_interval_relative_to_close_sp']!=[-11016,-2848]
            or gate.canonical(item['verified'])!=gate.canonical(BYTE_CUSTODY_VERIFIED)
            or item['tools_sha256']!=interval['tools_sha256']
            or gate.canonical(item['scope'])!=gate.canonical(BYTE_CUSTODY_SCOPE)
            or gate.canonical(item['vectors'])!=gate.canonical(BYTE_CUSTODY_VECTORS)
            or item['theorems']!=BYTE_CUSTODY_THEOREMS
            or item['semantic_controls']!=BYTE_CUSTODY_CONTROLS):
        raise ValueError('retired byte custody differs from the selected software or lifetime contract')
    return {'proof_sha256':RECEIPTS[RETIRED_BYTE_CUSTODY],
            'interval_proof_sha256':RECEIPTS[RETIRED_INTERVAL_COVERAGE],
            'custody_proof_sha256':RECEIPTS[INTERLEAVED_EPOCH_CUSTODY],
            'kernel_sha256':item['kernel_sha256'],**profile,**BYTE_CUSTODY_SCOPE,
            'stopped_fixture_schedules':BYTE_CUSTODY_VECTORS['stopped_schedules']}


def selected_retired_interval_coverage(name, service, evidence):
    item = evidence[RETIRED_INTERVAL_COVERAGE]
    handoff = evidence[RETIRED_EPOCH_HANDOFF]
    clear = evidence[GUEST_WORKER_REUSED_FRAME_CLEAR]
    custody = evidence[INTERLEAVED_EPOCH_CUSTODY]
    profile = item['profiles'][name]
    parents = (RETIRED_EPOCH_HANDOFF, GUEST_WORKER_REUSED_FRAME_CLEAR, INTERLEAVED_EPOCH_CUSTODY)
    if (item['schema'] != 'retired-interval-coverage-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or not (item['kernel_sha256'] == handoff['kernel_sha256'] == clear['kernel_sha256'] == custody['kernel_sha256'])
            or gate.canonical(profile) != gate.canonical(handoff['profiles'][name])
            or profile['service_sha256'] != service
            or any(clear['profiles'][name][k] != v for k, v in profile.items())
            or profile['retired_interval_relative_to_close_sp'] != [-11016, -2848]
            or gate.canonical(item['scope']) != gate.canonical(RETIRED_BYTE_SCOPE)
            or gate.canonical(item['vectors']) != gate.canonical(RETIRED_BYTE_VECTORS)
            or gate.canonical(item['verified']) != gate.canonical(23)
            or item['zva_block_bytes'] != [4 << n for n in range(10)]
            or item['tools_sha256'] != handoff['tools_sha256']
            or item['theorems'] != ['frame_slice','exact_full','zero_at','entire_interval_zero','from_retirement','piece','coverage']):
        raise ValueError('retired interval coverage differs from selected software or byte contract')
    return {'proof_sha256': RECEIPTS[RETIRED_INTERVAL_COVERAGE],
            'handoff_proof_sha256': RECEIPTS[RETIRED_EPOCH_HANDOFF],
            'clear_proof_sha256': RECEIPTS[GUEST_WORKER_REUSED_FRAME_CLEAR],
            'custody_proof_sha256': RECEIPTS[INTERLEAVED_EPOCH_CUSTODY],
            'kernel_sha256': item['kernel_sha256'], **profile, **RETIRED_BYTE_SCOPE,
            'alignments_coverable_before_last_page_clear': RETIRED_BYTE_VECTORS['full_interval_before_whole_last_page']}


def selected_reused_frame_clear(name, service, evidence):
    item = evidence[GUEST_WORKER_REUSED_FRAME_CLEAR]
    freed = evidence[GUEST_WORKER_PAGE_RELEASE]
    anon = evidence[GUEST_WORKER_ANONYMOUS_PTE]
    word = evidence[CANCELLED_WORKER_RETURN_WORD]
    native = word['profiles'][name]
    source = freed['profiles'][name]
    expected_row = {**source, 'word_relative_to_close_sp': native['word_relative_to_close_sp'],
                    'public_word_hex_at_qualified_cancel_exit': native['little_endian_hex']}
    semantics = dict(freed['semantics_sha256'])
    semantics['proof/guest-worker-page-release/release.py'] = freed['article_sha256']['release.py']
    parents = (GUEST_WORKER_PAGE_RELEASE, GUEST_WORKER_ANONYMOUS_PTE, CANCELLED_WORKER_RETURN_WORD)
    if (item['schema'] != 'guest-worker-reused-frame-clear-v1'
            or item['parents_sha256'] != {key: RECEIPTS[key] for key in parents}
            or item['semantics_sha256'] != semantics or item['tools'] != freed['tools']
            or item['solvers'] != ['Z3', 'Bitwuzla']
            or set(item['profiles']) != {'original', 'framed'}
            or item['kernel_sha256'] != freed['kernel_sha256'] or item['kernel_sha256'] != anon['kernel_sha256']
            or item['kernel_sha256'] != word['kernel_sha256'] or native['service_sha256'] != service
            or source['service_sha256'] != service or source != anon['profiles'][name]
            or gate.canonical(item['profiles'][name]) != gate.canonical(expected_row)):
        raise ValueError('worker frame clear differs from the measured inputs or native word')
    first, end = native['word_relative_to_close_sp']
    if (first != -3144 or end != first + 8 or native['little_endian_hex'] != '544cb40000000000'
            or gate.canonical(item['scope']) != gate.canonical(REUSED_CLEAR_SCOPE)
            or gate.canonical(item['native_traces']) != gate.canonical(REUSED_CLEAR_TRACES)
            or item['negative_controls'] != ['skip_next_zero_block', 'invert_loop_exit', 'lose_actual_allocator_caller']):
        raise ValueError('worker frame clear has different scope, linked traces or horizon')
    table = []
    for power in range(10):
        width = 4 << power
        total = 4096 // width
        offsets = [(sp + first) % 4096 for sp in range(0, 4096, 16)]
        first_zero = [offset // width + 1 for offset in offsets]
        covered = [(offset + 7) // width + 1 for offset in offsets]
        table.append({'block_bytes': width, 'blocks_in_frame': total, 'sp_alignments': 256,
                      'known_word_first_all_zero_min_max': [min(first_zero), max(first_zero)],
                      'arbitrary_eight_bytes_fully_covered_min_max': [min(covered), max(covered)],
                      'stopped_prefixes': 256 * (total + 1),
                      'word_zero_before_full_clear': sum(total - n for n in first_zero)})
    if gate.canonical(item['per_block']) != gate.canonical(table):
        raise ValueError('worker frame clear has different stopped-prefix geometry')
    return {'proof_sha256': RECEIPTS[GUEST_WORKER_REUSED_FRAME_CLEAR],
            'page_release_proof_sha256': RECEIPTS[GUEST_WORKER_PAGE_RELEASE],
            'public_word_proof_sha256': RECEIPTS[CANCELLED_WORKER_RETURN_WORD],
            'kernel_sha256': item['kernel_sha256'], **expected_row, **REUSED_CLEAR_SCOPE,
            'zva_block_bytes': [r['block_bytes'] for r in table],
            'stopped_prefixes': sum(r['stopped_prefixes'] for r in table),
            'word_zero_before_full_clear': sum(r['word_zero_before_full_clear'] for r in table)}


def selected_public_return_word(name, service, evidence):
    item = evidence[CANCELLED_WORKER_RETURN_WORD]
    custody = evidence[INTERLEAVED_EPOCH_CUSTODY]
    cancellation = evidence[CANCELLED_WORKER_LIFETIME]
    teardown = evidence[WORKER_LIFETIME_CONTINUATION]['profiles'][name]
    row = item['profiles'][name]
    parents = (RETIRED_DECODER_BOUNDARY, RETIRED_DECODER_RESPONSE_WRITE, WORKER_LIFETIME_CONTINUATION,
               CANCELLED_WORKER_LIFETIME, INTERLEAVED_EPOCH_CUSTODY)
    if (item['schema'] != 'cancelled-worker-public-return-word-v1'
            or item['parents_sha256'] != {k: RECEIPTS[k] for k in parents}
            or item['kernel_sha256'] != custody['kernel_sha256']
            or row['service_sha256'] != service or service != custody['profiles'][name]['service_sha256']
            or service != cancellation['profiles'][name]['elf_sha256'] or service != teardown['service_sha256']
            or row['retired_interval_relative_to_close_sp'] != custody['profiles'][name]['retired_interval_relative_to_close_sp']
            or row['exit_syscall'] != custody['profiles'][name]['exit_syscall']
            or set(item['profiles']) != {'original', 'framed'}):
        raise ValueError('public return word has different predecessor, image or native horizon')

    # Reconcile the saved linked value with each native allocator preservation interval.
    word = bytes.fromhex('544cb40000000000')
    expected = {}
    for page, cases in teardown['pages'].items():
        expected[page] = {}
        for branch, outcome in cases.items():
            lo, hi = outcome['preserved_worker_relative_interval']
            credited = [b for i, b in enumerate(word) if lo <= -968 + i < hi]
            expected[page][branch] = {
                'complete_word_preserved': credited == list(word),
                'known_nonzero_bytes': len(credited) - credited.count(0),
                'known_zero_bytes_lower_bound': outcome['previous_zero_bytes_preserved'] + credited.count(0)}
    if (row['little_endian_hex'] != word.hex()
            or row['word_relative_to_response_io_sp'] != [-968, -960]
            or row['word_relative_to_close_sp'] != [-3144, -3136]
            or gate.canonical(row['by_allocator_page_bytes']) != gate.canonical(expected)
            or gate.canonical(item['scope']) != gate.canonical(PUBLIC_RETURN_WORD_SCOPE)
            or item['controls'] != ['wrong_saved_register', 'subsequent_overwrite_of_saved_word', 'clear_entry_is_not_return']
            or (item['verified_new_lemmas'], item['verified_joint_items']) != (2, 39)
            or item['verifier_sha256'] != custody['tools_sha256'] or item['capstone'] != '5.0.6'):
        raise ValueError('public return word differs from its native range, custody theorem or scope')
    return {'proof_sha256': RECEIPTS[CANCELLED_WORKER_RETURN_WORD],
            'cancellation_proof_sha256': RECEIPTS[CANCELLED_WORKER_LIFETIME],
            'custody_proof_sha256': RECEIPTS[INTERLEAVED_EPOCH_CUSTODY],
            'kernel_sha256': item['kernel_sha256'], **row, **PUBLIC_RETURN_WORD_SCOPE}


def selected_interleaved_epoch_custody(name, service, evidence):
    item = evidence[INTERLEAVED_EPOCH_CUSTODY]
    stopped = evidence[RETIRED_EPOCH_HANDOFF]
    alias = evidence[RETIRED_FRAME_TRANSLATIONS]
    inputs = {f'proof/retired-epoch-handoff/{n}':stopped['article_sha256'][n] for n in ('ledger.rs','alias.rs')}
    inputs['proof/retired-frame-translations/translations.rs'] = alias['article_sha256']['translations.rs']
    if (item['schema'] != 'interleaved-epoch-custody-v1'
            or item['parents_sha256'] != {k:RECEIPTS[k] for k in (RETIRED_EPOCH_HANDOFF,RETIRED_FRAME_TRANSLATIONS)}
            or item['parent_modules_sha256'] != inputs or item['tools_sha256'] != stopped['tools_sha256']
            or item['profiles'] != stopped['profiles'] or item['profiles'][name]['service_sha256'] != service
            or item['kernel_sha256'] != stopped['kernel_sha256'] or item['kernel_sha256'] != alias['kernel_sha256']):
        raise ValueError('interleaved custody has different proof, kernel or service inputs')
    if (item['scope'] != CUSTODY_SCOPE or item['verified'] != CUSTODY_VERIFIED
            or item['negative_controls'] != CUSTODY_CONTROLS or item['vectors'][name] != CUSTODY_VECTORS):
        raise ValueError('interleaved custody changes its generation, inventory or disposition scope')
    return {'proof_sha256':RECEIPTS[INTERLEAVED_EPOCH_CUSTODY],
            'single_epoch_proof_sha256':RECEIPTS[RETIRED_EPOCH_HANDOFF],
            'translation_proof_sha256':RECEIPTS[RETIRED_FRAME_TRANSLATIONS],
            'kernel_sha256':item['kernel_sha256'],'service_sha256':service,**item['scope']}


def selected_retired_epoch_handoff(name, service, evidence):
    item = evidence[RETIRED_EPOCH_HANDOFF]
    parent_keys = (CANCELLED_WORKER_LIFETIME,GUEST_WORKER_EXIT_MM,GUEST_WORKER_PRESENT_PTE,
                   GUEST_WORKER_PAGE_RELEASE,GUEST_WORKER_ANONYMOUS_PTE,RETIRED_FRAME_TRANSLATIONS)
    freed = evidence[GUEST_WORKER_PAGE_RELEASE]
    canc = evidence[CANCELLED_WORKER_LIFETIME]['profiles'][name]
    translations = evidence[RETIRED_FRAME_TRANSLATIONS]
    if (item['schema'] != 'retired-epoch-handoff-v1'
            or item['parents_sha256'] != {k:RECEIPTS[k] for k in parent_keys}
            or item['profiles'] != freed['profiles'] or item['profiles'][name]['service_sha256'] != service
            or canc['elf_sha256'] != service or canc['retired_snapshot']['half_open_interval'] != [-11016,-2848]
            or any(evidence[k]['kernel_sha256'] != item['kernel_sha256'] for k in parent_keys[1:])
            or item['translation_module_sha256'] != translations['article_sha256']['translations.rs']
            or item['tools_sha256'] != translations['tools_sha256']):
        raise ValueError('epoch handoff differs from the selected proof inputs')
    if (item['scope'] != EPOCH_SCOPE or item['negative_controls'] != EPOCH_CONTROLS
            or item['verified'] != EPOCH_VERIFIED or item['vectors'][name] != EPOCH_VECTORS):
        raise ValueError('epoch handoff changes stopped census or conditional authorization')
    return {'proof_sha256':RECEIPTS[RETIRED_EPOCH_HANDOFF],
            'allocator_proof_sha256':RECEIPTS[GUEST_WORKER_PAGE_RELEASE],
            'alias_proof_sha256':RECEIPTS[RETIRED_FRAME_TRANSLATIONS],
            'service_sha256':service,'kernel_sha256':item['kernel_sha256'],**item['scope']}


def selected_guest_worker_page_release(name, service, evidence):
    item = evidence[GUEST_WORKER_PAGE_RELEASE]
    page = evidence[GUEST_WORKER_PRESENT_PTE]
    fault = evidence[GUEST_WORKER_ANONYMOUS_PTE]
    if (item['schema'] != 'guest-worker-page-release-v1'
            or item['parents_sha256'] != {k: RECEIPTS[k] for k in (GUEST_WORKER_PRESENT_PTE,GUEST_WORKER_ANONYMOUS_PTE)}
            or item['kernel_sha256'] != page['kernel_sha256'] or item['kernel_sha256'] != fault['kernel_sha256']
            or item['profiles'] != page['profiles'] or item['profiles'] != fault['profiles']
            or item['profiles'][name]['service_sha256'] != service or item['tools'] != fault['tools']
            or item['solvers'] != ['Z3','Bitwuzla']):
        raise ValueError('page release differs from the selected kernel, service or parent')
    branches = [dict(initial_refs=r,active_lru=active,percpu_inserted=f,same_frame_returned=a)
                for r,f,a in [('two_or_more',False,False),('one',True,False),('one',True,True)]
                for active in (False,True)]
    if (len(item['native']) != len(branches)
            or any(any(row[k] != value for k,value in want.items())
                   or not 0 < row['native_metadata_stores'] < row['steps'] for row,want in zip(item['native'],branches))
            or item['symbols']['get_page_from_freelist'] != '0x115fc0'
            or item['symbols']['release_pages'] != '0x11e08c'
            or item['symbols']['__cpu_clear_user_page'] != '0x1b040'
            or item['negative_controls'] != [
                'lose_original_gather_page','increment_instead_of_drop_reference','free_even_when_reference_survives',
                'keep_old_hot_list_head','read_free_list_tail_instead_of_hot_head','lose_reacquired_page_reference',
                'clear_a_different_frame_after_ordinary_returns']):
        raise ValueError('page release changes a refcount, allocator or clear path')
    scope = item['scope']
    yes = ('held_reference_blocks_allocator_release','last_reference_enters_percpu_hot_list',
           'reached_matching_allocation_returns_original_pfn','next_anonymous_clear_receives_same_pfn',
           'native_stores_before_clear_classified_as_metadata','requires_ordinary_stable_anon_page_and_helpers',
           'requires_selected_singleton_full_mm_gather','requires_same_cpu_zone_migration_class_and_intact_hot_head',
           'requires_outer_allocators_reach_checked_cuts','requires_architectural_and_noninterference_conditions_for_zero_publication',
           'requires_progress_past_each_cut')
    no = ('observed_reallocation','guaranteed_eventual_reuse','other_reallocation_paths_proved','all_aliases_revoked',
          'remote_tlb_invalidation_proved','dma_exclusion_proved','physical_erasure','safe_reuse_proved')
    if ([scope[k] for k in ('retired_interval_bytes','frame_bytes','gather_count_at_checked_release')] != [8168,4096,1]
            or any(scope[k] is not True for k in yes) or any(scope[k] is not False for k in no)):
        raise ValueError('page release changes lifetime, reachability or isolation scope')
    return {'proof_sha256': RECEIPTS[GUEST_WORKER_PAGE_RELEASE],
            'previous_pte_proof_sha256': RECEIPTS[GUEST_WORKER_PRESENT_PTE],
            'next_fault_proof_sha256': RECEIPTS[GUEST_WORKER_ANONYMOUS_PTE],
            'kernel_sha256': item['kernel_sha256'],'service_sha256':service,
            **scope}


def selected_guest_worker_anonymous_pte(name, service, evidence):
    item = evidence[GUEST_WORKER_ANONYMOUS_PTE]
    page = evidence[GUEST_WORKER_PRESENT_PTE]
    switch = evidence[GUEST_WORKER_CONTEXT_SWITCH]
    translations = evidence[RETIRED_FRAME_TRANSLATIONS]
    required = (GUEST_WORKER_PRESENT_PTE, GUEST_WORKER_CONTEXT_SWITCH, RETIRED_FRAME_TRANSLATIONS)
    if (item['schema'] != 'guest-worker-anonymous-pte-v1'
            or item['parents_sha256'] != {key: RECEIPTS[key] for key in required}
            or any(item['kernel_sha256'] != parent['kernel_sha256'] for parent in (page,switch,translations))
            or item['profiles'] != page['profiles'] or item['profiles'] != switch['profiles']
            or item['profiles'][name]['service_sha256'] != service
            or item['solvers'] != ['Z3','Bitwuzla'] or item['tools'] != page['tools']):
        raise ValueError('anonymous PTE proof differs from the selected guest, service or translation parents')
    native = item['native']
    faults = native['faults']
    if ([(f['mode'], f['clear_calls'], f['pte_writes']) for f in faults] != [
            ('nonexecutable',1,1),('executable',1,1),('occupied_after_allocation',1,0),('allocation_failed',0,0)]
            or any(f['nonglobal'] is not True or f['el0'] is not True or f['store'] != '0x147f14'
                   or f['frame_mask'] != '0xfffffffff000' or f['clear_before_store_barrier'] is not True
                   for f in faults[:2])
            or [r['index'] for r in native['protection_table']] != list(range(16))
            or any((int(r['image_word'],16) & 2048) == 0 for r in native['protection_table'])
            or [(r['old_index'],r['new_index']) for r in native['stack_protection_changes']] != [(3,3),(3,7),(7,3),(7,7)]
            or [r['flags'] for r in native['exec_stack']] != ['0x118173','0x118177']
            or [(r['block_bytes'],r['blocks_per_page']) for r in native['clear_iterations']]
                    != [(4 << i,4096 // (4 << i)) for i in range(10)]
            or item['symbols']['do_page_fault'] != '0x71e540' or item['symbols']['clear_page'] != '0x6faf28'):
        raise ValueError('anonymous PTE proof changes page coverage, publication or stopped fault behavior')
    scope = item['scope']
    yes = ('direct_guest_user_fault','published_pte_non_global','published_frame_matches_cleared_frame',
           'dmb_ishst_after_clear_before_publication','requires_architectural_zva_effect',
           'requires_same_translation_source','requires_no_intervening_writes',
           'requires_ordinary_private_anonymous_write_fault','requires_allocator_normal_page_and_memcg_success',
           'requires_stable_kernel_objects_and_abi')
    no = ('same_frame_reallocated_observed','cow_copy_route_proved','all_aliases_revoked',
          'remote_tlb_invalidation_proved','dma_exclusion','physical_erasure','safe_reuse_proved','deployed_kernel_selected')
    if (scope['dc_zva_coverage_bytes'] != 4096 or scope['architecture_block_exponents'] != [0,9]
            or any(scope[field] is not True for field in yes)
            or any(scope[field] is not False for field in no)
            or item['negative_controls'] != [
                'clear_different_direct_page','double_zero_stride','omit_zva','remove_prepublication_barrier',
                'publish_different_frame','skip_occupied_slot_recheck','write_zero_instead_of_user_descriptor',
                'global_instead_of_non_global_image_table_word']):
        raise ValueError('anonymous PTE proof changes its architectural or isolation scope')
    return {'proof_sha256': RECEIPTS[GUEST_WORKER_ANONYMOUS_PTE],
            'previous_page_proof_sha256': RECEIPTS[GUEST_WORKER_PRESENT_PTE],
            'previous_switch_proof_sha256': RECEIPTS[GUEST_WORKER_CONTEXT_SWITCH],
            'translations_proof_sha256': RECEIPTS[RETIRED_FRAME_TRANSLATIONS],
            'service_sha256': service, 'kernel_sha256': item['kernel_sha256'],
            'dc_zva_coverage_bytes': scope['dc_zva_coverage_bytes'],
            **{field: scope[field] for field in (*yes,*no)}}


def selected_retired_frame_translations(switch, evidence):
    result = evidence[RETIRED_FRAME_TRANSLATIONS]
    parents = {key: RECEIPTS[key] for key in (GUEST_WORKER_CONTEXT_SWITCH, GUEST_WORKER_PRESENT_PTE)}
    if (result['schema'] != 'retired-frame-translations-v1' or result['parents_sha256'] != parents
            or switch['proof_sha256'] != parents[GUEST_WORKER_CONTEXT_SWITCH]
            or switch['previous_proof_sha256'] != parents[GUEST_WORKER_PRESENT_PTE]
            or switch['kernel_sha256'] != result['kernel_sha256']):
        raise ValueError('retired frame translation proof selects a different kernel or predecessor')
    scope = result['scope']
    if (scope['theorem'] != 'all_cpus_after_stop' or result['verified'] != 10
            or scope['regime'] != 'one VMID and stage-1 EL0/EL1 translation regime'
            or any(scope[k] is not True for k in ('arbitrary_cpu_interleaving', 'arbitrary_stop',
                    'per_cpu_local_invalidation_credit', 'requires_post_clear_table_coverage',
                    'requires_no_stale_global_or_other_asid_alias', 'requires_no_stale_refill_after_barriers',
                    'requires_hardware_translation_semantics'))
            or scope['deployment_safe_reassignment'] is not False or scope['physical_erasure'] is not False):
        raise ValueError('retired frame translation proof changes its alias or hardware premises')
    return {'proof_sha256': RECEIPTS[RETIRED_FRAME_TRANSLATIONS], 'kernel_sha256': switch['kernel_sha256'],
            'service_sha256': switch['service_sha256'], 'parents_sha256': parents, 'scope': scope}


def selected_guest_worker_context_switch(name, service, evidence):
    item = evidence[GUEST_WORKER_CONTEXT_SWITCH]
    page = evidence[GUEST_WORKER_PRESENT_PTE]
    death = evidence[GUEST_WORKER_EXIT_MM]
    row = item['profiles'][name]
    if (item['schema'] != 'guest-worker-context-switch-v1'
            or item['parents_sha256'] != {k:RECEIPTS[k] for k in (GUEST_WORKER_PRESENT_PTE,GUEST_WORKER_EXIT_MM)}
            or row['service_sha256'] != service or row != page['profiles'][name] or row != death['profiles'][name]
            or item['kernel_sha256'] != page['kernel_sha256'] or item['kernel_sha256'] != death['kernel_sha256']
            or page['scope']['present_pte_cleared'] is not True or page['scope']['full_mm_helper_issues_tlbi'] is not False
            or (death['detach']['current_task_mm_offset'],death['detach']['active_mm_offset']) != (960,968)):
        raise ValueError('context switch selects a different guest, worker or previous PTE')
    scope = item['scope']
    control = item['control']
    cases = item['native']['context_switches']
    expected = {(m,b,u,d) for m in ('rollover','fresh','fast','no_pending') for b in (8,16) for u in (False,True) for d in (False,True)}
    if (item['solvers'] != ['Z3','Bitwuzla'] or control['format_bits'] != [8,16] or control['possible_cpu_limit'] != 128
            or (control['boot_tcr_a1'],control['boot_tcr_as']) != (1,1)
            or control['test_and_clear_call'] != '0x1c2dc' or control['local_vmalle1'] != '0x1c2e8'
            or control['pending_register_install_dominators'] != ['0x1c2dc','0x1c2e4','0x1c2e8','0x1c2f4','0x1c2f8','0x1c310']
            or control['ttbr_reached_call_sites'] != ['0x1c370','0x1c428']
            or len(cases) != 32 or {(r['mode'],r['asid_bits'],r['upper_pending_word'],r['linear_pgd']) for r in cases} != expected
            or any(r['local_vmalle1'] != int(r['mode'] in ('rollover','fresh')) for r in cases)
            or len(item['native']['cpu_mask_iterator']) != 6
            or [r['bits'] for r in item['native']['generation_rollover']] != [8,16]):
        raise ValueError('context switch changes a local invalidate, CPU scan or register installation case')
    positive = ('requires_completed_serialized_rollover','requires_cpu_in_possible_mask',
                'requires_valid_cpu_offsets_and_runtime_objects','requires_non_global_for_asid_separation',
                'hardware_tlb_effect_assumed','ordinary_runtime_alternatives_match_image',
                'requires_no_allocator_generation_wraparound','requires_different_incoming_user_mm',
                'departing_worker_mm_null_and_active_mm_owned','first_activation_on_that_cpu',
                'pending_cpu_local_vmalle1_before_incoming_ttbr','fresh_first_candidate_checked')
    negative = ('fast_path_issues_tlbi','all_generations_asid_uniqueness','remote_tlb_invalidation_proved',
                'all_aliases_revoked','physical_erasure','safe_reuse_proved','deployed_kernel_selected')
    if (any(scope[k] is not True for k in positive) or any(scope[k] is not False for k in negative)
            or item['negative_controls'] != ['keep_nonzero_active_token_at_rollover','arm_only_first_64_cpus',
                    'retain_pending_bit_after_test','omit_local_vmalle1','do_not_install_incoming_asid',
                    'lose_new_asid_pair_allocation','every_ordinary_context_switch_flushes']):
        raise ValueError('context switch changes its hardware or rollover assumptions and isolation scope')
    return {'proof_sha256':RECEIPTS[GUEST_WORKER_CONTEXT_SWITCH],
            'previous_proof_sha256':RECEIPTS[GUEST_WORKER_PRESENT_PTE],
            'kernel_sha256':item['kernel_sha256'],'service_sha256':service,
            **{k:scope[k] for k in ('pending_cpu_local_vmalle1_before_incoming_ttbr','requires_completed_serialized_rollover',
                                    'requires_cpu_in_possible_mask','requires_non_global_for_asid_separation',
                                    'hardware_tlb_effect_assumed','fast_path_issues_tlbi','remote_tlb_invalidation_proved',
                                    'all_aliases_revoked','physical_erasure','safe_reuse_proved','deployed_kernel_selected')}}


def selected_guest_worker_present_pte(name, service, evidence):
    item = evidence[GUEST_WORKER_PRESENT_PTE]
    parent = evidence[GUEST_WORKER_EXIT_MM]
    row = item['profiles'][name]
    if (item['schema'] != 'guest-worker-present-pte-v1'
            or item['parents_sha256'] != {GUEST_WORKER_EXIT_MM:RECEIPTS[GUEST_WORKER_EXIT_MM]}
            or item['kernel_sha256'] != parent['kernel_sha256']
            or row['service_sha256'] != service or row != parent['profiles'][name]
            or parent['native_proof']['retired_range']['call'] != 'unmap_page_range'
            or parent['scope']['pte_removal_proved'] is not False):
        raise ValueError('present PTE proof selects a different service, kernel or prior mapping')
    scope = item['scope']
    steps = item['numeric']
    geo = steps['retired_geometry']
    if (scope['page_bytes'] != 4096 or scope['pte_bytes'] != 8 or scope['table_levels'] != 3
            or scope['index_bits'] != [30,21,12] or item['sites']['pte_clear'] != '0x143c74'
            or geo['retired_extent_bytes'] != parent['native_proof']['retired_range']['retired_bytes_in_request']
            or geo['possible_pages_intersected'] != [2,3]
            or geo['all_bytes_project_to_pages_in_the_qualified_vma'] is not True
            or item['solvers'] != ['Z3','Bitwuzla']
            or len(steps['full_mm_tlb_cuts']) != 2 or any(r['tlbi_instructions'] != 0 for r in steps['full_mm_tlb_cuts'])
            or {(r['resident'],r['more']) for r in steps['segment_continuation_steps']} !=
               {(r,m) for r in (False,True) for m in (False,True)}):
        raise ValueError('present PTE proof changes the native page walk, clear or full-mm TLB cut')
    if (any(scope[k] is not True for k in ('present_pte_cleared','old_word_retained_in_kernel_frame',
                'first_segment_walk_from_unmap_page_range','later_segment_requires_reached_cursor',
                'requires_normal_user_ram_descriptor','requires_stable_locked_table','requires_same_current_mm_and_vma_tables',
                'prefix_progress_requires_holes_or_simple_anonymous_pages_and_batch_space'))
            or any(scope[k] is not False for k in ('full_mm_helper_issues_tlbi','remote_tlb_invalidation_proved',
                'all_aliases_revoked','physical_erasure','safe_reuse_proved','deployed_kernel_selected'))
            or item['controls'] != ['different_virtual_page_index','publish_nonzero_pte','lose_returned_old_descriptor',
                'narrower_than_page_gather_update','advance_resident_slot_by_four','mandatory_tlbi_on_the_full_mm_helper']):
        raise ValueError('present PTE proof changes reachability, TLB, alias, or disposition assumptions')
    return {'proof_sha256':RECEIPTS[GUEST_WORKER_PRESENT_PTE], 'previous_proof_sha256':RECEIPTS[GUEST_WORKER_EXIT_MM],
            'kernel_sha256':item['kernel_sha256'], 'service_sha256':service,
            'pte_bytes':8, 'page_bytes':4096, 'present_pte_cleared':True,
            'requires_reached_present_user_pte':True, 'later_segment_requires_reached_cursor':True,
            'full_mm_helper_issues_tlbi':False, 'remote_tlb_invalidation_proved':False,
            'all_aliases_revoked':False, 'physical_erasure':False, 'deployed_kernel_selected':False}


def selected_guest_vsock_dequeue(name, service, evidence):
    item = evidence[GUEST_VSOCK_DEQUEUE]
    guest = evidence[GUEST_WORKER_EXIT_MM]
    if (item['schema'] != 'guest-vsock-dequeue-v1'
            or item['parents_sha256'] != {k: RECEIPTS[k] for k in (GUEST_WORKER_EXIT_MM, GUEST_WORKER_PRESENT_PTE)}
            or item['profiles'][name] != service or guest['profiles'][name]['service_sha256'] != service
            or item['kernel_sha256'] != guest['kernel_sha256'] or item['kernel_banner'] != guest['kernel_banner']):
        raise ValueError('vsock dequeue guest or service differs')
    n, link, scope = item['native'], item['linkage'], item['scope']
    expected = {(order,single) for order in ('less','equal','more') for single in (False,True)}
    if (item['solvers'] != ['Z3','Bitwuzla'] or item['transport']['version'] != '0.5.5'
            or item['transport']['guest_read_flags'] != 0 or link['symbols']['virtio_transport_stream_dequeue'] != '0x6fab10'
            or link['recvmsg_dequeue_call'] != '0x6f5f08' or link['transport_table'] != '0x9e4030'
            or {d['queue_shape'] for d in n['append']} != {'empty','one','many'}
            or {(d['packet_residual_compared_to_requested_residual'],d['singleton']) for d in n['dequeue']} != expected
            or n['entry_instructions'] != 46 or n['terminal_return_instructions'] != 34
            or scope['receiver_local_guest_queue_only'] is not True
            or scope['assumes_successful_copy_to_iter'] is not True
            or scope['assumes_valid_stable_objects_and_ordinary_locks'] is not True
            or scope['copy_and_link_validation_helpers_inlined'] is not False
            or scope['client_tcp_kernel_covered'] is not False or scope['sender_commit_equals_receiver_backlog'] is not False
            or scope['empty_backlog_forces_eof'] is not False or scope['production_segmentation_law'] is not None
            or scope['positive_demand_limit'] != 2147483647):
        raise ValueError('vsock queue cut or receive boundary differs')
    return {'proof_sha256':RECEIPTS[GUEST_VSOCK_DEQUEUE], 'service_sha256':service,
            'kernel_sha256':item['kernel_sha256'], 'guest_read_flags':0,
            'native_head_cases':len(n['dequeue']), 'native_tail_cases':len(n['append']),
            'requires_ordinary_successful_copy':True, 'receiver_local_guest_queue_only':True,
            'client_tcp_kernel_covered':False, 'sender_commit_equals_receiver_backlog':False,
            'production_segmentation_law':None, 'empty_backlog_forces_eof':False}


def selected_guest_worker_exit_mm(name, service, evidence):
    item = evidence[GUEST_WORKER_EXIT_MM]
    boot = evidence[EIF_BOOTSTRAP_IDENTITY]
    worker = evidence[CANCELLED_WORKER_LIFETIME]['profiles'][name]
    row = item['profiles'][name]
    kernel = item['kernel_sha256']
    if (item['schema'] != 'guest-worker-exit-mm-v1'
            or item['parents_sha256'] != {k:RECEIPTS[k] for k in (EIF_BOOTSTRAP_IDENTITY,CANCELLED_WORKER_LIFETIME)}
            or row['service_sha256'] != service or worker['elf_sha256'] != service
            or kernel != boot['components']['kernel']['sha256']
            or kernel != boot['published_aarch64_blobs']['Image']['sha256']
            or item['kernel_git_blob'] != boot['published_aarch64_blobs']['Image']['git_blob']
            or item['kernel_bytes'] != boot['published_aarch64_blobs']['Image']['bytes']):
        raise ValueError('guest worker selects a different kernel image, service or parent')
    interval = row['retired_interval_relative_to_close_sp']
    gate = item['dispatch']
    detach = item['detach']
    proof = item['native_proof']
    native_range = proof['retired_range']
    if (interval != worker['retired_snapshot']['half_open_interval'] or interval != [-11016,-2848]
            or row['exit_syscall'] != [94,0] or not worker['cases']
            or any(c['exit_syscall'] != row['exit_syscall'] for c in worker['cases'])
            or item['kallsyms_count'] != 30965 or item['solvers'] != ['Z3','Bitwuzla']
            or gate['syscall_number'] != 94 or gate['status_at_do_exit_on_sole_thread_no_prior_group_exit'] != 0
            or gate['target'] != item['link_time_symbols_as_image_offsets']['sys_exit_group']
            or detach['current_task_mm_offset'] != 960 or detach['clear_store'] != '0x28358'
            or detach['nonnull_dominators_of_file_release'] != [detach['clear_store'],detach['mmput_call']]
            or {c['case'] for c in proof['ordinary_mm_cases']} != {'other_users','last_user'}
            or native_range['call'] != 'unmap_page_range' or native_range['range'] != ['vm_start','vm_end']
            or native_range['retired_bytes_in_request'] != interval[1] - interval[0]
            or native_range['ordinary_vma_flag_clear'] != 22):
        raise ValueError('guest worker changes the syscall, address-space owner or unmap request')
    scope = item['scope']
    if (scope['kernel_receives_same_worker_svc'] != 'deployment condition'
            or any(scope[k] is not True for k in (
                'ordinary_64bit_el0_svc_and_no_syscall_work','requires_reached_ordinary_mm_cut',
                'requires_same_current_task_after_kernel_helpers','requires_valid_separated_native_objects_and_helper_frames',
                'sole_thread_no_prior_group_exit','active_mm_agrees','no_core_dump','last_mm_user_required_for_unmap',
                'ordinary_mm_flags_and_no_locked_pages','requires_stack_vma_in_same_mm','requires_stable_finite_vma_list',
                'requires_return_of_intervening_helpers'))
            or any(scope[k] is not False for k in (
                'pte_removal_proved','physical_erasure','alternate_mappings_excluded','deployed_kernel_selected'))
            or scope['physical_epoch_disposition_requires'] != 'successful teardown and A-TEARDOWN'
            or item['controls'] != ['dispatch_loads_neighboring_table_page','nonnull_exit_skips_detachment',
                                    'old_task_mm_never_clears','nonlast_mm_user_count_unchanged',
                                    'vma_iterator_loses_successor','request_discards_vma_lower_bound']):
        raise ValueError('guest worker changes its runtime, PTE or physical disposition boundary')
    return {'proof_sha256':RECEIPTS[GUEST_WORKER_EXIT_MM], 'kernel_sha256':kernel, 'service_sha256':service,
            'syscall_number':gate['syscall_number'], 'worker_status_argument':row['exit_syscall'][1],
            'retired_interval_relative_to_close_sp':interval, 'bytes_in_page_range_request':native_range['retired_bytes_in_request'],
            'last_mm_user_required_for_unmap':True, 'requires_reached_ordinary_mm_cut':True,
            'requires_stack_vma_in_same_mm':True, 'pte_removal_proved':False, 'physical_erasure':False,
            'deployed_kernel_selected':False}


def selected_cancelled_worker_lifetime(name, service, evidence):
    item = evidence[CANCELLED_WORKER_LIFETIME]
    row = item['profiles'][name]
    before = evidence[WORKER_LIFETIME_CONTINUATION]['profiles'][name]
    reset = evidence[DECODER_RETURN_LIFETIME]['images'][name]
    cancels = [r for r in evidence[WORKER_CANCELLATION]['images'] if r['elf_sha256'] == service]
    parents = (WORKER_LIFETIME_CONTINUATION, DECODER_RETURN_LIFETIME, WORKER_CANCELLATION, LIFECYCLE)
    if (item['parents_sha256'] != {k:RECEIPTS[k] for k in parents} or len(cancels) != 1
            or any(h != service for h in (row['elf_sha256'], before['service_sha256'], reset['elf_sha256']))
            or evidence[LIFECYCLE]['elf_sha256'][name] != service
            or cancels[0]['common_native_result']['pending_close']['socket_close_syscalls'] != 0):
        raise ValueError('cancelled worker selects a different service or snapshot proof')
    scope = item['scope']
    if (item['schema'] != 'cancelled-worker-lifetime-v1'
            or scope['from'] != 'connected_close_call_after_reset_and_workspace_drop'
            or scope['horizon'] != 'first_exit_group_syscall_entry'
            or scope['arbitrary_stdio_horizon'] != 'entrance_to___stdio_exit'
            or scope['supervisor_exact_child_reap_requires'] != 'A-WAIT and worker termination'
            or scope['supervisor_after_exact_reap'] != 'POWER_OFF and permanent park on return'
            or scope['physical_epoch_disposition_requires'] != 'successful teardown and A-TEARDOWN'
            or any(scope[k] is not True for k in ('enabled_pending_at_connected_close', 'active_aio_count_zero',
                   'sole_thread_empty_cleanup_and_clean_tsd', 'uncontended_runtime_locks',
                   'no_asynchronous_signal_handler_or_interfering_writes', 'exit_horizon_requires_quiescent_linked_stdio',
                   'finite_exclusive_failures_per_eventual_store', 'ordinary_linux_signal_syscall_abi',
                   'stack_separate_from_tls_and_image', 'nonaliasing_active_tls_and_static_fields',
                   'ordinary_receipt_failure_may_request_exit_zero'))
            or any(scope[k] is not False for k in ('asserts_cancellation_will_arise','kernel_disposal_observed',
                                                   'physical_erasure','restart_or_mapping_reuse_observed'))):
        raise ValueError('cancelled worker changes a runtime, syscall or platform limit')
    snapshot = row['retired_snapshot']
    actual = row['cases']
    cuts = sorted(arm['before_connected_close'] for arm in reset['arms'].values())
    expected = {(site, done, flag) for site in cuts for done in (False,True) for flag in (-1,0)}
    if (cuts != ['0xb0d414','0xb0d448'] or len(actual) != 8
            or {(c['site'], c['fini_guard_nonzero'], c['inherited_lock_flag']) for c in actual} != expected
            or any(c['exit_syscall'] != [94,0] or c['prior_syscalls'] != [135,135]
                   or c['if_exit_group_returns'] != [93,0] or c['kernel_mask_output'] != [-192,8]
                   or c['tested_bootstrap_thread_pointer'] != cancels[0]['common_native_result']['fresh_thread']['thread_pointer']
                   or c['retry_sites'] != (['0xb8d960','0xb8da70','0xb8e17c','0xb8e260']
                       if c['inherited_lock_flag'] == -1 else ['0xb8e17c','0xb8e260']) for c in actual)
            or snapshot['half_open_interval'] != reset['retired_session_sp_interval']
            or snapshot['half_open_interval'] != [-11016,-2848] or snapshot['preserved_bytes'] != 8168
            or snapshot['additional_zero_bytes'] != 0 or snapshot['nearest_stack_clearance'] != 2496
            or snapshot['deepest_stack_byte_access'] != -352
            or row['controls'] != ['wrong_exit_status','wrong_mask_length','omit_fini_array_walk','lost_store_exclusive_retry']):
        raise ValueError('cancelled worker changes a checked native case or the retired interval')
    inherited = {page:{reason:[r['receipt_snapshot_bytes_preserved'],r['previous_zero_bytes_preserved']]
                       for reason,r in reasons.items()} for page,reasons in before['pages'].items()}
    if row['receipt_decision_equality_and_known_zeros'] != inherited:
        raise ValueError('cancelled worker changes the inherited receipt equality or zero count')
    return {'proof_sha256':RECEIPTS[CANCELLED_WORKER_LIFETIME], 'conditional_horizon':scope['horizon'],
            'close_entry_bytes_preserved':8168, 'additional_zero_bytes':0,
            'receipt_bytes_and_known_zeros':inherited, 'requires_quiescent_stdio':True,
            'exit_group_status':0, 'physical_erasure':False, 'kernel_disposal_observed':False}


def selected_worker_lifetime_continuation(name, service, evidence):
    item = evidence[WORKER_LIFETIME_CONTINUATION]
    row = item['profiles'][name]
    reset = evidence[DECODER_RETURN_LIFETIME]['images'][name]
    io = evidence[RETIRED_DECODER_RESPONSE_WRITE]['images'][name]
    handoff = evidence[SERVICE_HANDOFF]['profiles'][name]
    if (any(item['parents_sha256'][key] != RECEIPTS[key] for key in (
                DECODER_RETURN_LIFETIME, SERVICE_HANDOFF, RETIRED_DECODER_RESPONSE_WRITE, RETIRED_DECODER_BOUNDARY))
            or any(image != service for image in (row['service_sha256'], reset['elf_sha256'],
                                                   io['elf_sha256'], handoff['elf_sha256']))):
        raise ValueError('worker lifetime continuation selects a different service or owner')
    scope = item['scope']
    if (any(scope[k] is not True for k in ('stable_zero_log_filter', 'no_active_aio', 'normally_returning_close',
            'no_pending_cancellation_on_checked_path', 'initialized_valid_mallocng_arena', 'stable_allocator_page_size',
            'successful_error_allocations', 'requires_allocator_kernel_separation', 'reached_response_and_decision'))
            or scope['horizon'] != 'before_connected_close' or scope['physical_erasure'] is not False
            or scope['covers_unwind_or_process_disposal'] is not False):
        raise ValueError('worker lifetime continuation changes the qualified runtime or disposal scope')
    owner = row['ownership']
    abi = row['provider_and_error_abi']
    if (row['earlier_zero_geometry'] != {'interval':[-1040,-984],'first':-800,'stride':4,'count':32}
            or owner['owner_and_sentinel_replays'] != 66 or owner['moved_from_zero'] != 0x48
            or owner['provider_offset'] != 224 or owner['channel_offset'] != 0x570
            or owner['frame_entries'] != ['0xb06440', '0xb06554']
            or abi['default_log_level_address'] != '0xbc1800' or abi['aio_count_address'] != '0xbc2110'
            or abi['resolved_drop_entries'] != {'0xbac520': '0xb13720', '0xbae3e8': '0xb41860', '0xbae4f8': '0xb417dc'}
            or abi['allocator_requests_bytes'] != [27,24,40,8] or abi['ordinary_provider_words_copied_bytes'] != 56
            or row['new_zero_bytes_credited'] != 0 or io['zero_bytes_preserved'] != 88
            or reset['preserved_reset_entry_bytes'] != 8168 or io['retired_interval_worker_sp'] != [-8840,-672]):
        raise ValueError('worker lifetime continuation changes the original owner, decision or reset snapshot')
    failures = {}
    for page, depth, kept, zeros, success_depth in (
            ('4096', 768, 8072, 64, 352), ('16384', 960, 7880, 56, 416),
            ('65536', 1152, 7688, 0, 480)):
        costs = row['pages'][page]
        for case in ('match', 'frame_error', 'short_or_mismatch', 'existing_small_slots'):
            success = case in ('match', 'existing_small_slots')
            low = -success_depth if success else -depth
            expected = {'deepest_possible_worker_relative_write': low,
                        'preserved_worker_relative_interval': [-8840,min(-672,low)],
                        'receipt_snapshot_bytes_preserved': 8168 if success else kept,
                        'previous_zero_bytes_preserved': 88 if success else zeros}
            if costs[case] != expected:
                raise ValueError('worker lifetime continuation changes per-page retained receipt bytes')
        failures[page] = {'bytes': kept, 'previous_zero_bytes': zeros}
    return {'proof_sha256': RECEIPTS[WORKER_LIFETIME_CONTINUATION], 'service_sha256': service,
            'horizon': 'before_connected_close', 'matched_receipt_bytes': 8168,
            'matched_previous_zero_bytes': 88, 'failure_by_page_size': failures,
            'failure_with_existing_small_slots_bytes': 8168, 'additional_zero_bytes': 0,
            'physical_erasure': False}


def selected_decoder_return_lifetime(name, service, evidence):
    item = evidence[DECODER_RETURN_LIFETIME]
    io = evidence[RETIRED_DECODER_RESPONSE_WRITE]['images'][name]
    teardown = evidence[WORKER_TEARDOWN]
    row = item['images'][name]
    scope = item['scope']
    if (item['parents_sha256'][RETIRED_DECODER_RESPONSE_WRITE] != RECEIPTS[RETIRED_DECODER_RESPONSE_WRITE]
            or item['parents_sha256'][WORKER_TEARDOWN] != RECEIPTS[WORKER_TEARDOWN]
            or any(item['parents_sha256'][path] != teardown['parent_evidence_sha256'][path] for path in (
                'proof/model-decoder/kv-lifetime-evidence.json', 'proof/model-decoder/large-zero-evidence.json'))
            or row['elf_sha256'] != service or io['elf_sha256'] != service
            or not any(r['elf_sha256'] == service for r in teardown['images'])):
        raise ValueError('decoder return lifetime references a different native cleanup or service')
    if (not all(scope[k] is True for k in ('ordinary_native_returns', 'typed_allocator_arena_required',
                                            'nested_group_geometry_required', 'external_kernel_memory_semantics'))
            or any(scope[k] is not False for k in ('receipt_bytes_identified_through_entire_teardown',
                        'includes_close_or_platform_disposal', 'physical_erasure'))):
        raise ValueError('decoder return lifetime changes the ordinary allocator or disposal scope')
    success, failure = row['arms']['zero_status'], row['arms']['nonzero_status']
    frontier = row['receipt_to_first_provider_lookup']
    span = [bound - 0x880 for bound in io['retired_interval_worker_sp']]
    if (success != {'first': '0xb0d380', 'reset': '0xb0d434', 'drop': '0xb0d440', 'before_connected_close': '0xb0d448'}
            or failure != {'first': '0xb0d390', 'new_error_box_bytes': 8, 'reset': '0xb0d3fc',
                           'drop': '0xb0d408', 'before_connected_close': '0xb0d414'}
            or row['retired_session_sp_interval'] != span or span != [-11016, -2848]
            or row['preserved_reset_entry_bytes'] != 8168 or row['additional_zero_bytes'] != 0
            or frontier != {'before_pc': '0xb06398', 'deepest_byte_below_protocol_sp': 80,
               'snapshot_preserved_bytes': 8168, 'previous_zero_bytes': io['zero_bytes_preserved']}
            or frontier['previous_zero_bytes'] != 88):
        raise ValueError('decoder return lifetime changes the entry snapshot or exit cut')
    rank = row['allocator_rank']
    pages = row['nested_allocator_pages']
    if (rank['physical_classes'] != 48 or rank['max_simultaneous_group_frames'] != 49
            or rank['mapped_group_terminal'] is not True or row['stack_depth_bound'] != 1648
            or row['stack_clearance_bytes'] != -span[1] - row['stack_depth_bound']
            or any((pages[str(size)]['maximum_group_frames'], pages[str(size)]['stack_depth_bound']) != bounds
                   for size, bounds in ((4096, (7, 304)), (16384, (9, 368)), (65536, (11, 432))))):
        raise ValueError('decoder return lifetime changes the bounded recursive allocator footprint')
    return {'proof_sha256': RECEIPTS[DECODER_RETURN_LIFETIME], 'service_sha256': service,
            'preserved_reset_entry_bytes': row['preserved_reset_entry_bytes'], 'additional_zero_bytes': 0,
            'before_connected_close': [success['before_connected_close'], failure['before_connected_close']],
            'stack_clearance_bytes': row['stack_clearance_bytes'],
            'identical_to_receipt_decision_snapshot_at_close_proved': False, 'physical_erasure': False}


def selected_retired_decoder_response_write(name, service, evidence):
    item = evidence[RETIRED_DECODER_RESPONSE_WRITE]
    row = item['images'][name]
    predecessor = evidence[RETIRED_DECODER_BOUNDARY]['images'][name]
    entry = predecessor['response_write_entry']
    parents = (RETIRED_DECODER_BOUNDARY, SERVICE_RECEIPT, RESPONSE_DIGEST, RESPONSE_FRAME, ACCEPTED_REQUEST)
    scope = item['scope']
    cuts = {'write_return': '0xb05d2c', 'read_return': '0xb05d70', 'digest_return': '0xb05d8c',
            'digest_match': '0xb05da4', 'digest_mismatch': '0xb05de8', 'short_receipt': '0xb05de8',
            'write_or_read_error': '0xb05d38'}
    if (item['parents_sha256'] != {k: RECEIPTS[k] for k in parents}
            or any(elf != service for elf in (row['elf_sha256'], predecessor['elf_sha256'],
                                              evidence[SERVICE_RECEIPT]['images'][name]['elf_sha256']))
            or row['cutpoints'] != cuts or scope['ordinary_kernel_buffer_effects'] is not True
            or scope['externally_separate_worker_stack_tls_and_global'] is not True
            or any(scope[k] is not False for k in ('includes_nonlocal_cancellation_handler', 'includes_postdecision_owner_teardown',
                                                   'physical_zeroization', 'receipt_origin_authenticated_here', 'reads_live_process_data'))):
        raise ValueError('retired stack during response I/O changes the selected service, return site or scope')
    start, end = (offset - entry['serve_frame_bytes'] for offset in predecessor['retired_interval'])
    if ([start, end] != row['retired_interval_worker_sp'] or end - start != row['retired_bytes_preserved']
            or row['zero_bytes_preserved'] != entry['zero_lower_bound'] or row['additional_zero_bytes_credited'] != 0
            or row['post_seal_overwritten_lower_bound'] != entry['written_lower_bound']
            or row['direct_store_clearance_bytes'] != 144):
        raise ValueError('retired stack during response I/O changes the inherited byte or zeroing guarantee')
    return {'proof_sha256': RECEIPTS[RETIRED_DECODER_RESPONSE_WRITE], 'service_sha256': service,
            'preserved_bytes': end - start, 'minimum_zero_bytes': row['zero_bytes_preserved'],
            'write_or_read_error': cuts['write_or_read_error'], 'receipt_match': cuts['digest_match'],
            'receipt_mismatch': cuts['digest_mismatch'], 'physical_zeroization': False}


def selected_retired_decoder_boundary(name, service, evidence):
    item = evidence[RETIRED_DECODER_BOUNDARY]
    row = item['images'][name]
    sites = evidence[NATIVE_SERVICE_RECORD_SITES]
    scope = item['scope']
    if (row['elf_sha256'] != service or sites['service_images_sha256'][name] != service
            or row['selected_vtable_sha256'] != sites['graph']['cipher_table_sha256']
            or item['parents_sha256'][NATIVE_SERVICE_RECORD_SITES] != RECEIPTS[NATIVE_SERVICE_RECORD_SITES]
            or not all(scope[k] is True for k in ('private_nonwrapping_stack', 'ordinary_helper_abi_and_separated_effects',
                                                  'successful_last_attempt', 'normal_response_seal_required_for_overwrite'))
            or any(scope[k] is not False for k in ('unwinding_or_external_thread_cancellation_after_transfer',
                                                   'all_session_copies_erased'))):
        raise ValueError('retired decoder boundary selects a different service, cipher or lifetime scope')
    seal, write = row['response_seal'], row['response_write_entry']
    if (row['retired_interval'] != [-8648, -480] or seal['cutpoint'] != '0xb0e368'
            or write['worker_ret_pc'] != '0xb05cf8' or write['write_entry'] != '0xb06554'
            or (write['written_lower_bound'], write['zero_lower_bound']) != (seal['written'], seal['zero'])
            or (seal['written'], seal['zero']) != (256, 88)
            or (seal['unclassified_for_overwrite'], seal['outside_zero_certificate']) != (8168 - 256, 8168 - 88)):
        raise ValueError('retired decoder boundary changes the checked stack interval or guaranteed writes')
    return {'proof_sha256': RECEIPTS[RETIRED_DECODER_BOUNDARY], 'retired_bytes_at_chat_return': 8168,
            'normal_write_entry': write['write_entry'], 'minimum_overwritten_bytes': seal['written'],
            'minimum_zero_bytes': seal['zero'], 'all_session_copies_erased': False}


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


def selected_bootstrap_pid1_supervision(profile, service, evidence):
    return select_supervision(profile, service, evidence[BOOTSTRAP_PID1], evidence[LIFECYCLE],
                              RECEIPTS[LIFECYCLE], RECEIPTS[BOOTSTRAP_PID1])


def selected_worker_teardown(name, service, evidence):
    record = evidence[WORKER_TEARDOWN]
    lifecycle = evidence[LIFECYCLE]
    matching = [r for r in record['images'] if r['elf_sha256'] == service]
    sockets = [r for r in evidence[ACCEPTED_SOCKET]['images'] if r['image'] == service]
    if (len(matching) != 1 or len(sockets) != 1 or service != lifecycle['elf_sha256'][name]
            or any(record['parent_evidence_sha256'][p] != RECEIPTS[p]
                   for p in (ACCEPTED_SOCKET, HARDEN, LIFECYCLE, STOPPED_PUBLIC_OBSERVER))):
        raise ValueError('worker teardown selects a different image, lifecycle or public observer')
    row = matching[0]
    paths = row['post_service_ordinary_paths']
    if (row['application_connection'] != sockets[0]['machine'] or row['controller_cuts'] != lifecycle['each_image']['cuts']
            or row['close_errno_join_solvers'] != ['Z3', 'Bitwuzla'] or record['observer']['extracted_traces'] != 36):
        raise ValueError('worker teardown selects a different accepted descriptor, controller or trace set')
    for arm, (count, status) in {'success': (2, 1), 'error': (16, 0)}.items():
        branch = paths[arm]
        steps = branch['mandatory_calls']
        if (branch['ordinary_guard_paths'] != count or branch['ordinary_status'] != status
                or steps.count('stream close') != 1 or steps.count('reset') != 1 or steps.count('workspace') != 1
                or not steps.index('reset') < steps.index('workspace') < steps.index('stream close')):
            raise ValueError('worker teardown changes ordinary cleanup order or result')
    return {'proof_sha256': RECEIPTS[WORKER_TEARDOWN], 'service_sha256': service,
            'ordinary_paths': {arm: branch['ordinary_guard_paths'] for arm, branch in paths.items()},
            'reset_and_workspace_drop_before_accepted_stream_close': True,
            'peer_eof_requires_separate_observation': True,
            'pending_cancellation': selected_worker_cancellation(service, row, evidence)}


def selected_nsm_returned_response(name, service, evidence):
    item = evidence[NSM_RETURNED_RESPONSE]
    row = item['profiles'][name]
    failed = evidence[NSM_FAILED_ISSUANCE]['profiles'][name]
    request = evidence[NSM_REQUEST]['shared_result']
    parents = (NSM_FAILED_ISSUANCE, NSM_INTERVAL, NSM_REQUEST, ISSUANCE_REFINEMENT)
    scope = item['scope']
    codes = ('Success', 'InvalidArgument', 'InvalidIndex', 'InvalidResponse', 'ReadOnlyIndex',
             'InvalidOperation', 'BufferTooSmall', 'InputTooLarge', 'InternalError')
    cases = {'EmptyIovec': 8, **{case: i for i, case in enumerate(codes)}}
    native, guests = row['native_post_syscall'], row['direct_decoder_guest']
    if (item['schema'] != 'nsm_returned_response_v1' or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or row['elf_sha256'] != service or failed['elf_sha256'] != service or row['caller'] != failed['caller']
            or row['request_prefix'] != {k: request[k] for k in ('trace_sha256', 'instructions', 'executed_code_sha256')}
            or scope['kernel_status'] != 0 or scope['device_error_variants'] != len(codes) or scope['zero_length_iovec'] is not True
            or (scope['public_after_separate_grant'], scope['empty_attestation_document'], scope['pending']) !=
                ('Missing', 'Malformed', 'authorization-only prefix') or set(native) != set(cases) or set(guests) != set(cases)):
        raise ValueError('returned NSM response changes the service, request, caller or public disclosure')
    for case, code in cases.items():
        trace = native[case]
        empty = case == 'EmptyIovec'
        guest = {'serde_tag': '0xffffffffffffffff' if empty else '0x8000000000000007',
                 'decoded_error_code': None if empty else code}
        if (trace['code'] != code or trace['serde'] != ('DecodeError' if empty else 'Error')
                or trace['response_load_bytes'] != trace['received_bytes'] or (trace['received_bytes'] == 0) != empty
                or (trace['return_error'], trace['poison'], trace['response_wipes']) != (19, 1, 2)
                or trace['released_allocations'] != [12288, 128] or guests[case] != {cpu: guest for cpu in ('max', 'cortex-a72')}):
            raise ValueError('returned NSM response changes the decoder result, cleanup or independent guest evidence')
    return {'proof_sha256': RECEIPTS[NSM_RETURNED_RESPONSE], 'kernel_status': 0,
            'canonical_error_variants': len(codes), 'empty_response_after_grant': 'Missing',
            'empty_attestation_document': 'Malformed', 'pending_emits_completed_round': False,
            'decoder_guest_profiles': ['cortex-a72', 'max']}


def selected_failed_nsm_issuance(name, service, evidence):
    item = evidence[NSM_FAILED_ISSUANCE]
    parents = (NSM_REQUEST, NSM_INTERVAL, CAUSAL_ISSUER_SAMPLER, ISSUANCE_COUPLING, ISSUANCE_REFINEMENT)
    row, scope = item['profiles'][name], item['scope']
    if (row['elf_sha256'] != service or evidence[NSM_REQUEST]['profiles'][name]['elf_sha256'] != service
            or any(item['parents_sha256'].get(p) != RECEIPTS[p] for p in parents)
            or item['parents_sha256'].get('proof/nsm-issuer/probe-evidence.json') !=
               '5f37f2f6fe7aef12620e7cba98a326a54343edaf13cc0a074a1442c7d572573c'
            or row['caller']['call'] != '0xb0e77c' or row['caller']['absent_offer_store'] != '0xb0e7c4'
            or scope['linux_errno_inclusive'] != [1, 4095] or scope['syscall'] != '0xb891ac'
            or scope['returned'] != 'Missing after separate grant'
            or scope['stopped'] != 'authorization-only prefix; no completed issuance round'
            or set(item['prefix_verification']) != {'positive', 'clear_poison_after_failure',
                                                     'pending_published_as_missing', 'returned_error_is_setup_denial'}):
        raise ValueError('failed NSM issuance selects a different native image, caller or issuer prefix')
    guest = row['closed_fd_guest']
    if ((row['linux_errno_90']['response_error_code'], row['remaining_linux_errnos']['response_error_code']) != (7, 8)
            or any(row[k]['response_wipes'] != 2 or row[k]['releases'] != [12288, 128]
                   for k in ('linux_errno_90', 'remaining_linux_errnos'))
            or guest['poison'] != 1 or (guest['first_error'], guest['same_handle_error']) != (19, 19)):
        raise ValueError('failed NSM issuance changes a cleanup or the continued device handle')
    return {'proof_sha256': RECEIPTS[NSM_FAILED_ISSUANCE], 'syscall': scope['syscall'],
            'linux_errno_inclusive': scope['linux_errno_inclusive'], 'pending_emits_completed_round': False,
            'returned_error_after_grant': 'Missing', 'closed_fd_guest_errno': guest['guest_errno']}


def selected_nsm_request(name, service, record):
    row, shared = record['profiles'][name], record['shared_result']
    if row['elf_sha256'] != service:
        raise ValueError('NSM request selects a different service image')
    check_image_report(service, shared, row['cli_output_sha256'], 'NSM request', sort_keys=True)
    # Match the returned claim to the complete native write sequence for this
    # particular HOL byte-string definition and the response iovec capacity.
    used = 0
    writes = []
    for size, capacity in ((1, 0), (1, 8), (11, 8), (1, 16), (1, 16), (9, 16), (2, 32),
                           (32, 32), (1, 64), (5, 64), (1, 64), (1, 128), (10, 128), (1, 128)):
        writes.append([used, capacity, size])
        used += size
    conditions = shared['symbolic_conditions']
    if type(conditions) is not int or conditions <= 0:
        raise ValueError('NSM request report has no symbolic conditions')
    batches = (conditions + 99) // 100
    if (shared['entry'] != '0xb139a4' or shared['stopped_before'] != '0xb891ac'
            or shared['canonical_definition_sha256'] != 'a0fa60c258bf078139daf3e8c3e995afce4637d7aea9fd65271f9a999980d57c'
            or gate.canonical(shared['writer_calls']) != gate.canonical(writes)
            or gate.canonical(shared['allocations'][-1:]) != gate.canonical([[0xb0f1e0, 12288]])
            or gate.canonical(shared['solver_batches']) != gate.canonical({'Z3': batches, 'Bitwuzla': batches})
            or shared['witnessed_reallocation_patterns'] != 16):
        raise ValueError('NSM request report disagrees with the canonical encoder or ioctl boundary')
    return {'entry': shared['entry'], 'stopped_before': shared['stopped_before'],
            'binding_bytes': 32, 'request_bytes': used, 'response_capacity': 12288,
            'canonical_definition_sha256': shared['canonical_definition_sha256'],
            'report_sha256': row['cli_output_sha256'],
            'scope': 'Unpoisoned issuer entry to the ioctl instruction under successful allocator contracts. '
                     'Kernel delivery, device response and attestation issuance require separate evidence.'}


def checked_machine_exports(path, names, expected_log, expected_statements):
    raw = gzip.decompress((gate.ROOT / path).read_bytes())
    if hashlib.sha256(raw).hexdigest() != expected_log:
        raise ValueError(f'selected native transcript hash differs: {path}')
    text = raw.decode()
    if path == OPEN_LOG:
        pattern, end = r'^ZDR_THEOREM (\w+)\n(.*?)\nZDR_END_THEOREM \1$', 'ZDR_NATIVE_WIPE_PROOF_COMPLETE'
    elif path == CLIENT_OPEN_LOG:
        pattern, end = r'^BEGIN (\w+)\n(.*?)\nEND \1$', 'SELECTED CLIENT OPEN VERIFIED'
    elif path == CLIENT_LOG:
        pattern, end = r'^BEGIN (\w+)\n(.*?)\nEND \1$', 'ALL SIX SELECTED CLIENT RESULTS VERIFIED'
    else:
        raise ValueError(f'unknown selected native transcript: {path}')
    rows = re.findall(pattern, text, re.MULTILINE | re.DOTALL)
    if (not text.endswith(end + '\n') or tuple(k for k, _ in rows) != names
            or any(not term.startswith('|- ') or term.count('ensures arm') !=
                   (0 if path == CLIENT_OPEN_LOG and k == 'CLIENT_SECOND_READ_OPEN_GEOMETRY' else 1) for k, term in rows)):
        raise ValueError(f'expected closed native exports without call premises: {path}')
    if path == CLIENT_OPEN_LOG:
        body = {k: ' '.join(term.split()) for k, term in rows}
        verdict = 'snow_handshake_tag k (word 0) lo hi = expected'
        for k, terms in {
                'CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT': ('read PC s = word 5322704', 'read PC s = lr',
                    'C_ARGUMENTS [receiver; key; word 0; ad; word 32; tag; word 16; dst] s',
                    'read (memory :> bytes128 tag) s = expected', f'read X0 s = word (bitval ({verdict}))',
                    f'({verdict} ==> read X1 s = word 0)', 'read (memory :> bytes256 obj) s = word 0'),
                'CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH': ('read PC s = word 3687904',
                    f'if {verdict} then word 3687920 else word 3688320', 'read (memory :> bytes256 obj) s = word 0'),
                'CLIENT_SECOND_READ_OPEN_GEOMETRY': ('aligned 16 (word 67108864)', 'APPEND client_open_regions',
                    '[word 3687320,1548]')}.items():
            if (any(item not in body[k] for item in terms)
                    or (k == 'CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH' and body[k].count('read PC s =') != 2)):
                raise ValueError(f'client tag verdict or native geometry differs: {k}')
    hashes = {k: hashlib.sha256(term.encode()).hexdigest() for k, term in rows}
    if hashes != expected_statements:
        raise ValueError(f'selected native statement hashes differ: {path}')
    return hashes


def selected_transport_open(name, service, evidence):
    entry, fixed, length, verdict = (evidence[k] for k in (TRANSPORT_OPEN, OPEN32, OPEN_LENGTH, OPEN_VERDICT))
    for predecessor, descendant in ((TRANSPORT_OPEN, fixed), (OPEN32, length), (OPEN_LENGTH, verdict)):
        if descendant['verified_inputs'][predecessor] != RECEIPTS[predecessor]:
            raise ValueError('transport open selects a different predecessor')

    def check_reports(record, reports):
        row = record['images'][name]
        if row['elf_sha256'] != service:
            raise ValueError('transport open selects a different service image')
        for key, common in reports.items():
            check_image_report(service, common, row[key], f'transport open {key}')
        return row

    public = entry['same_image_results']
    public_row = check_reports(entry, {'static_report_sha256': public,
                                       'vector_report_sha256': entry['guest_results_per_image']})
    for proof in (fixed, length):
        check_reports(proof, {'static_report_sha256': proof['common_results']['hol'],
                              'vector_report_sha256': proof['common_results']['public_entry_vectors']})
    accepted, both = length['common_results']['hol'], verdict['common_results']
    verdict_row = check_reports(verdict, {'verdict_report_sha256': both,
                                         'accepted_and_altered_tag_vector_report_sha256':
                                             length['common_results']['public_entry_vectors']})
    symbols = both['native_symbols']
    prefix_symbols = {k: {f: public['symbols'][k][f] for f in ('pc', 'bytes', 'sha256')} for k in symbols}
    public_pc, detached_pc = symbols['aead_noise_decrypt']['pc'], symbols['aead_detached_decrypt']['pc']
    deps = verdict['qualified_dependencies']
    cumulative = length['independent_cumulative_replay']
    if (symbols != prefix_symbols or symbols != accepted['native_symbols']
            or symbols != fixed['common_results']['hol']['native_symbols']
            or (public_pc, detached_pc) != ('0xb41eac', '0xb446c0') or length['initial_pc'] != detached_pc):
        raise ValueError('transport open linked code or entry PCs disagree')
    if (entry['new_kernel']['model_lock_sha256'] != accepted['six_class_lock_sha256']
            or both['six_class_lock_sha256'] != accepted['six_class_lock_sha256']
            or both['extension_lock_sha256'] != accepted['stream_supplement_lock_sha256']):
        raise ValueError('transport open instruction models disagree')
    if (deps['length_source_commit'] != length['proof_source_commit']
            or deps['length_evidence_sha256'] != RECEIPTS[OPEN_LENGTH]
            or deps['12_export_log_sha256'] != accepted['kernel_log_sha256']
            or both['matching_log_sha256'] != accepted['kernel_log_sha256']
            or verdict['independent_cumulative_execution']['matching_receipt'] != cumulative
            or cumulative['all_statements_match'] is not True
            or verdict['independent_cumulative_execution']['all_statements_match'] is not True
            or length['earlier_32_byte_six_class_cumulative_replay']['source_and_image_receipt_sha256'] != RECEIPTS[OPEN32]):
        raise ValueError('transport open kernel proofs disagree')

    bounded, complete = evidence[PUBLIC_OPEN], evidence[COMPLETE_OPEN]
    for predecessor, descendant, link in ((OPEN_VERDICT, bounded, 'detached_predecessor_sha256'),
                                         (PUBLIC_OPEN, complete, 'public_predecessor_sha256')):
        if descendant['verified_inputs'][predecessor] != RECEIPTS[predecessor] or descendant[link] != RECEIPTS[predecessor]:
            raise ValueError('public Snow wrapper selects a different predecessor')
    short, full = bounded['common_results'], complete['common_results']
    check_reports(bounded, {'public_report_sha256': short,
                            'public_entry_vector_report_sha256': bounded['public_entry_vectors']})
    final_row = check_reports(complete, {'proof_report_sha256': full,
                                         'public_entry_vector_report_sha256': complete['public_entry_vectors'],
                                         'copy_vector_report_sha256': complete['copy_vectors']})
    scope = complete['scope']
    if (short['detached_log_sha256'] != both['kernel_log_sha256']
            or full['public_predecessor_log_sha256'] != short['kernel_log_sha256']
            or complete['kernel_replays']['identical_export_transcript_sha256'] != full['kernel_log_sha256']
            or short['native_symbols'] != full['native_symbols'] or full['linked_constants'] != short['linked_constants']
            or any(full['native_symbols'][k] != v for k, v in symbols.items())
            or full['native_symbols']['memcpy']['pc'] != scope['copy_entry']
            or full['native_symbols']['memcpy']['bytes'] != 396 or scope['public_entry'] != public_pc
            or scope['public_machine'] != OPEN_EXPORTS[-1] or scope['copy_machine'] != OPEN_EXPORTS[1]
            or scope['admitted_payload_bytes'] != [1, 65519] or scope['service_maximum_payload_bytes'] != 16401
            or type(scope['native_call_premises']) is not int or scope['native_call_premises'] != 0
            or final_row['public_entry_vector_report_sha256'] != verdict_row['accepted_and_altered_tag_vector_report_sha256']):
        raise ValueError('complete public Snow proof disagrees with the linked wrapper, copy, tag or admitted range')
    hashes = checked_machine_exports(OPEN_LOG, OPEN_EXPORTS, full['kernel_log_sha256'], full['statements_sha256'])

    return {
        'public_entry': {'pc': public_pc, 'scope': 'Wire copy and key initialization cuts.',
                         'static_report_sha256': public_row['static_report_sha256']},
        'public_entry_to_public_return': {
            'pc': public_pc, 'admitted_payload_bytes': scope['admitted_payload_bytes'],
            'service_maximum_payload_bytes': scope['service_maximum_payload_bytes'], 'native_call_premises': 0,
            'scope': 'From the key at X0, nonce, associated data and encrypted wire record through original RET '
                     'under the stated code, buffer and layout conditions.',
            'outcomes': scope['outcomes'], 'kernel_log_sha256': full['kernel_log_sha256'],
            'statements_sha256': hashes, 'proof_report_sha256': final_row['proof_report_sha256'],
            'copy_vector_report_sha256': final_row['copy_vector_report_sha256']},
        'detached_entry_to_public_return': {
            'pc': detached_pc, 'scope': verdict['scope'], 'match': verdict['matching_case'],
            'mismatch': verdict['mismatch_case'],
            'statements_sha256': {
                'CANDIDATE_SNOW_TRANSPORT_OPEN_BYTES': accepted['statements_sha256']['CANDIDATE_SNOW_TRANSPORT_OPEN_BYTES'],
                'CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT': both['statements_sha256']['CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT']},
            'static_report_sha256': verdict_row['verdict_report_sha256']},
        'public_entry_vector_report_sha256': verdict_row['accepted_and_altered_tag_vector_report_sha256']}


def formatted_report_sha256(data):
    return hashlib.sha256((json.dumps(data, sort_keys=True, indent=2) + '\n').encode()).hexdigest()


def selected_document(name, service, client, client_source, evidence):
    request = evidence[NSM_REQUEST]
    fixed = evidence[NSM_RESPONSE]
    interval = evidence[NSM_INTERVAL]
    approval = evidence[CLIENT_APPROVAL]
    wire = evidence[OFFER_WIRE]
    fixed_row, interval_row, wire_row = (r['profiles'][name] for r in (fixed, interval, wire))
    f, i, a, w = fixed['shared_result'], interval['shared_result'], approval['checked_result'], wire['shared_result']
    request_report = request['profiles'][name]['cli_output_sha256']
    if (fixed_row['elf_sha256'] != service or interval_row['elf_sha256'] != service
            or fixed_row['request_cli_sha256'] != request_report
            or f['request_evidence_sha256'] != RECEIPTS[NSM_REQUEST]
            or interval_row['fixed_response_cli_sha256'] != fixed_row['cli_output_sha256']
            or i['fixed_response_evidence_sha256'] != RECEIPTS[NSM_RESPONSE]):
        raise ValueError('NSM document return differs from the selected request, service or fixed response')
    for record, row, extra in [(f, fixed_row, 'request_cli_sha256'), (i, interval_row, 'fixed_response_cli_sha256')]:
        if extra in record:
            raise ValueError('NSM document shared report overrides its selected predecessor')
        check_image_report(service, {extra: row[extra], **record}, row['cli_output_sha256'], 'NSM document return', sort_keys=True)
    expected = [([0, 0], 24), ([1, 23], 24), ([24, 255], 25), ([256, 12262], 26)]
    if ([(x['document_bytes'], x['header_bytes']) for x in i['intervals']] != expected
            or any(x['request_executed_code_sha256'] != request['shared_result']['executed_code_sha256'] for x in i['intervals'])
            or i['maximum_document_length'] != 12262 or i['response_capacity'] != 12288
            or f['response_buffer_capacity'] != i['response_capacity']
            or f['issuer_entry'] != i['issuer_entry'] or f['ioctl_svc'] != i['ioctl_svc']
            or f['request_executed_code_sha256'] != request['shared_result']['executed_code_sha256']
            or i['fixed_map_prefix'] != 'a16b4174746573746174696f6ea168646f63756d656e74'
            or i['issuer_entry'] != request['shared_result']['entry'] or i['ioctl_svc'] != request['shared_result']['stopped_before']
            or i['issuer_ret'] != f['issuer_ret_instruction'] or i['issuer_ret'] != '0xb13a50'
            or i['solvers'] != ['Z3', 'Bitwuzla']):
        raise ValueError('NSM document interval, syscall or issuer return disagrees')
    upstream = {p.removeprefix('proof/'): RECEIPTS[p] for p in (NSM_INTERVAL, CLIENT_APPROVAL, ACCEPTED_SOCKET, RESPONDER_OWNER)}
    if ({'profile', 'service_sha256'}.intersection(w) or wire_row['service_sha256'] != service or w['client_sha256'] != client
            or w['upstream_sha256'] != upstream
            or formatted_report_sha256({'profile': name, 'service_sha256': service, **w}) != wire_row['complete_cli_sha256']):
        raise ValueError('offer wire evidence differs from the selected service, client or document proof')
    if (a['client_sha256'] != client or a['client_source'] != client_source
            or a['service_document_evidence_sha256'] != RECEIPTS[NSM_INTERVAL]
            or approval['source_sha256'][NSM_INTERVAL] != RECEIPTS[NSM_INTERVAL]
            or formatted_report_sha256(a) != approval['complete_cli_sha256']):
        raise ValueError('offer approval report selects a different client, document interval or verifier')
    expected_exits = {'approve': '0x384ee8', 'binding_mismatch': '0x3833d0', 'invalid_scalar': '0x383440',
                      'pki_rejected': '0x383440', 'signature_rejected': '0x383440',
                      **{f'deployment_{n}': '0x3833d0' for n in range(4)}}
    checks = ['PKI', 'COSE signing structure', 'SHA384', 'COSE signature', 'measurement SHA256', 'Noise primitive resolution']
    if ({k: v['endpoint'] for k, v in a['verdicts'].items()} != expected_exits
            or [call for call in a['verdicts']['approve']['calls'] if call in checks] != checks
            or a['verdicts']['pki_rejected']['calls'][-1:] != ['PKI']
            or a['verdicts']['signature_rejected']['calls'][-1:] != ['COSE signature']
            or a['root_der_sha256'] != '641a0321a3e244efe456463195d606317ed7cdcc3c1756e09893f3c68f79bb5b'
            or a['native_policy_vectors'] != {'matching_claims': 1, 'single_byte_deployment_errors': 128,
                                               'single_byte_measurement_errors': 32, 'single_byte_report_binding_errors': 32}):
        raise ValueError('offer approval root, authorization or rejection cut differs')
    pair = w['paired_socket_run']
    if (pair['document_sha256'] != f['qemu_returned_document_sha256']
            or pair['framed_bytes'] != f['document_bytes'] + 180 or pair['framed_bytes'] != 4576
            or pair['send_counts'] != [1, 3, 17, 257, 4298] or pair['receive_counts'] != [2, 2, 5, 128, 186, 4253]
            or pair['client_rejected_at'] != a['unmodified_client_tcp']['historical_document']
            or pair['client_rejected_at'][-1] != '0x383458'
            or set(w['encoder']) != {'byte_step', 'header_17_12262', 'header_1_16', 'reject_empty', 'vector_step'}
            or set(w['received_offer']) != {'borrowed_slice', 'insufficient_buffer'}
            or w['semantic_controls'].get('wrong Vec pointer', {}).get('counterexample') != 'returned Vec slice'
            or w['semantic_controls'].get('borrowed slice shifted', {}).get('counterexample') != 'exact borrowed document slice'
            or set(w['linked_service_calls']) != {'empty', 'positive', 'failed_body_write', 'failed_prefix_write'}
            or set(w['transport']) != {'send', 'receive'}
            or any(set(w['transport'][direction]) != {'body', 'prefix'} or
                   any(set(cut) != {'error', 'interrupted', 'progress', 'zero'} for cut in w['transport'][direction].values())
                   for direction in w['transport'])):
        raise ValueError('historical offer vector or byte-preserving transfer differs')
    prefix = evidence[PARTIAL_OFFER]
    observed = prefix['public_fixture']
    if (prefix['parents_sha256'] != {OFFER_WIRE: RECEIPTS[OFFER_WIRE]}
            or observed['profiles'][name] != wire_row or observed['client_sha256'] != client
            or observed['document_sha256'] != pair['document_sha256'] or observed['frame_sha256'] != pair['frame_sha256']
            or observed['frame_bytes'] != pair['framed_bytes'] or observed['document_bytes'] + 180 != pair['framed_bytes']
            or observed['archived_sends'] != pair['send_counts'] or observed['archived_reads'] != pair['receive_counts']):
        raise ValueError('partial offer proof selects different endpoints, public bytes or transfer boundaries')
    historical = evidence[HISTORICAL_OFFER]
    archive = historical['archived_aws']
    root_path = 'tee/nitro/aws-root.der'
    sample_path = 'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin'
    original_boundary = historical['production_boundary_sha256']
    client_boundary = {path.removeprefix('tee/boundary/src/'): digest
                       for path, digest in approval['source_sha256'].items() if path.startswith('tee/boundary/src/')}
    if (any(original_boundary.get(path) != digest for path, digest in client_boundary.items())
            or any(historical['inputs_sha256'][path] != approval['source_sha256'][path] for path in (root_path, sample_path))
            or archive['embedded_root_sha256'] != historical['inputs_sha256'][root_path]
            or archive['embedded_root_sha256'] != a['root_der_sha256']
            or archive['document_sha256'] != historical['inputs_sha256'][sample_path]
            or archive['document_sha256'] != pair['document_sha256']
            or archive['verification_unix_seconds'] != archive['document_timestamp_ms'] // 1000
            or archive['certificate_path_at_recorded_time'] is not True or archive['original_cose_signature'] is not True
            or archive['service_claims_accepted'] is not False or archive['service_rejection_stage'] != 'Document'):
        raise ValueError('historical offer verifier differs from the selected trust root, document or recorded verdict')
    packaged = evidence[PACKAGED_OFFER]
    fields = evidence[OFFER_POLICY_FIELDS]
    wire_format = evidence[POLICY_WIRE]
    if (packaged['parents_sha256'] != {p: RECEIPTS[p] for p in (HISTORICAL_OFFER, OFFER_POLICY_FIELDS, POLICY_WIRE)}
            or fields['inputs_sha256'][HISTORICAL_OFFER] != RECEIPTS[HISTORICAL_OFFER]
            or packaged['policy_wire_bytes'] != wire_format['wire_bytes']
            or packaged['native_host']['historical_document_sha256'] != archive['document_sha256']
            or packaged['native_host']['historical_service_rejection'] != archive['service_rejection_stage']):
        raise ValueError('raw policy approval selects a different policy format, verifier or archive')
    shared_sources = ((fields, 'proof/offer-policy-fields/fields.rs'),
                      (wire_format, 'proof/release-policy-wire/policy.rs'),
                      (wire_format, 'tee/nitro/deploy/package.py'),
                      (historical, root_path), (historical, 'tee/nitro/src/verify.rs'))
    if any(packaged['inputs_sha256'][path] != parent['inputs_sha256'][path] for parent, path in shared_sources):
        raise ValueError('raw policy approval selects different configuration or crypto sources')
    return {'service_elf_sha256': service, 'client_elf_sha256': client, 'response_capacity': i['response_capacity'],
            'canonical_document_bytes': [0, i['maximum_document_length']], 'offered_document_bytes': [1, 12262],
            'document_stream_offset': 180, 'canonical_es384_approval_bytes': [364, 12262],
            'packaged_offer_verifier': {'receipt_sha256': RECEIPTS[PACKAGED_OFFER],
                                        'policy_wire_sha256': RECEIPTS[POLICY_WIRE],
                                        'policy_fields_sha256': RECEIPTS[OFFER_POLICY_FIELDS],
                                        'policy_bytes': packaged['policy_wire_bytes']},
            'historical_offer_verifier': {'receipt_sha256': RECEIPTS[HISTORICAL_OFFER],
                                          'verification_unix_seconds': archive['verification_unix_seconds'],
                                          'certificate_path_verified': True, 'original_cose_signature_verified': True,
                                          'service_claims_accepted': False},
            'partial_offer': {'receipt_sha256': RECEIPTS[PARTIAL_OFFER], 'frame_bytes': observed['frame_bytes'],
                              'document_bytes': observed['document_bytes'], 'cut_positions_per_lane': observed['every_cut_per_lane']},
            'issuer_return': i['issuer_ret'], 'client_approval_success': expected_exits['approve'],
            'client_root_der_sha256': a['root_der_sha256'], 'request_report_sha256': request_report,
            'fixed_return_report_sha256': fixed_row['cli_output_sha256'], 'interval_report_sha256': interval_row['cli_output_sha256'],
            'offer_wire_report_sha256': wire_row['complete_cli_sha256'], 'approval_report_sha256': approval['complete_cli_sha256'],
            'historical_pair': {'document_sha256': pair['document_sha256'], 'frame_sha256': pair['frame_sha256'],
                                'client_rejection': pair['client_rejected_at'][-1]},
            'scope': 'A successful canonical ioctl response yields the owned document. An empty document stops before the offer. '
                     'For nonempty documents the client borrows the same bytes if the relay forwards the ordered prefix unchanged. '
                     'Canonical ES384 approval also requires the stated parser, certificate, signature, clock and policy contracts. '
                     'The paired historical software fixture rejected before Noise. Live issuance and remote peer identity require external evidence.'}


def selected_session_build(client, build, attested, approval):
    if (build['selected_client_sha256'] != client or build['revision'] != approval['checked_result']['client_source']
            or build['target'] != 'aarch64-unknown-linux-musl' or build['session_proof_sha256'] != RECEIPTS[ATTESTED_SESSION]
            or any(build['sources_sha256'][p] != attested['inputs_sha256'][p] for p in
                   ('tee/nitro/src/bin/client.rs', 'tee/nitro/src/protocol.rs', 'tee/nitro/src/verify.rs',
                    'tee/nitro/src/config.rs', 'tee/src/channel.rs', 'tee/nitro/aws-root.der', 'tee/Cargo.lock'))):
        raise ValueError('client build comparison selects different signed-session inputs')
    erasure, native = build['erasure'], build['native']
    reader = erasure['read_frame']
    if (len(erasure['common']) != 23 or not {'effects::connect', 'effects::request', 'effects::write_frame',
            'nitro_client::verify_claims_at', 'stdout::authorize', 'stdout::impl::write_to'}.issubset(erasure['common'])
            or reader['current'] != reader['staged'] or reader['pinned'] == reader['staged']):
        raise ValueError('client build comparison selects a different set of compiler bodies')
    layout_path = 'proof/client-approval/layout.json'
    raw = (gate.ROOT / layout_path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != approval['source_sha256'][layout_path]:
        raise ValueError('client build comparison selects a different approval layout')
    original = json.loads(raw)['connect']
    label = 'confined_boundary::effects::connect'
    connect = native[label]
    changes = {k:r['different_panic_lines'] for k,r in native.items() if r['different_panic_lines']}
    if (len(native) != 6 or (connect['selected_pc'], connect['bytes'], connect['selected_bytes_sha256']) !=
            (original['pc'], original['bytes'], original['sha256'])
            or changes != {label:{'3820':{'selected':308, 'pinned':308, 'current':383, 'staged':388}}}):
        raise ValueError('client build comparison selects a different linked connection routine or diagnostic')
    return {'receipt_sha256': RECEIPTS[SESSION_BUILD], 'selected_elf_sha256': client, 'source_revision': build['revision'],
            'common_mir_bodies': len(erasure['common']), 'tcp_frame_object_sha256': erasure['frame_object_sha256'],
            'linked_function_bytes': {key: row['bytes'] for key,row in native.items()},
            'connect_panic_source_lines': changes[label]['3820'],
            'rebuilds_equal_to_selected_elf': build['whole_elf_equal_to_selected'],
            'scope': 'Selected optimized bodies and linked ARM64 instruction ranges under the compiler and callee contracts.'}


def selected_session_owner(evidence):
    record = evidence[MONITORED_SESSION_OWNER]
    callback = evidence[MONITORED_SIGNING_CALLBACK]
    owner = evidence[RECEIPT_OWNER_SIGNING]
    api = record['interface']
    parents = (MONITORED_SIGNING_CALLBACK, SIGNING_KEY_IDENTITY, RECEIPT_OWNER_SIGNING)
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or record['tools_sha256'] != callback['tools_sha256']
            or record['staged_modules_sha256']['monitored_signing_positions.rs'] !=
               callback['staged_modules_sha256']['monitored_signing_positions.rs']
            or api['ordinary_entry'] != callback['source_entries'][0] or api['normalizer'] != callback['normalizer']
            or api['source'] != 'monitored_owner_approval::approve' or api['owner_theorem'] != 'monitored_session_owner::issuer_owner'
            or api['receipt_lemma'] != 'receipt_owner_signing::' + owner['approval_theorem']
            or api['occurrence'] != 'monitored_signing_positions::position'
            or record['original_issuer_snapshot'] is not True or record['caller_supplied_check_positions'] is not False):
        raise ValueError('monitored session owner selects a different issuer snapshot, signer identity or approval')
    return {'proof_sha256': RECEIPTS[MONITORED_SESSION_OWNER], 'theorem': api['owner_theorem'],
            'derives_verification_positions': True, 'requires_faithful_authority_record_at_decision': True}


def selected_duplex_response(name, service, client, attested, relay, evidence):
    proof = evidence[DUPLEX_RESPONSE]
    archive = proof['archive']
    native = archive['native_image_sha256']
    result = archive['schedules']['max/model-answer'][name]
    phases = evidence[SESSION_FRAMES]['phases']
    if (proof['parents_sha256'] != {p: RECEIPTS[p] for p in (ATTESTED_SESSION, NATIVE_RELAY)}
            or proof['tools_sha256'] != attested['tools_sha256']
            or proof['inputs_sha256']['tee/boundary/src/effects.rs'] != attested['inputs_sha256']['tee/boundary/src/effects.rs']
            or native != relay['native_image_sha256'] or native['client_sha256'] != client or native['service_sha256'][name] != service
            or proof['application_theorem'] != 'duplex_response::completed'
            or proof['client_postcondition'] != 'attested_client_session::delivered' or proof['service_entry'] != 'effects::serve'
            or proof['client_to_service_frames'] != phases[::2] or proof['service_to_client_frames'] != phases[1::2]
            or result['streams']['to_service']['payload_bytes'] != [48, 47, 32]
            or result['streams']['to_client']['payload_bytes'] != [48, 36]
            or archive['same_session_challenge_and_offer_in_arm_archive'] is not False
            or not all(proof[k] is True for k in ('ordinary_success_on_both_endpoints', 'requires_matching_relay_segments',
                                                 'requires_directional_noise_agreement'))):
        raise ValueError('duplex application proof selects a different service exchange, native scope or traffic premise')
    return {'proof_sha256': RECEIPTS[DUPLEX_RESPONSE], 'theorem': proof['application_theorem'],
            'requires_matching_relay_segments': True, 'requires_directional_noise_agreement': True,
            'arm_fixture_complete_output': result['client_completed_body'], 'arm_fixture_begins_after_approval': True}


def selected_monitored_session(client, attested, evidence):
    session = evidence[MONITORED_CLIENT_SESSION]
    callback = evidence[MONITORED_SIGNING_CALLBACK]
    parent_source = 'monitored_signing_callback.rs'
    if (session['parents_sha256'] != {p: RECEIPTS[p] for p in (ATTESTED_SESSION, MONITORED_SIGNING_CALLBACK)}
            or session['tools_sha256'] != attested['tools_sha256'] or session['tools_sha256'] != callback['tools_sha256']
            or session['erased_tools_sha256'] != callback['erased_tool_sha256'] or session['selected_parent_client_sha256'] != client
            or session['staged_modules_sha256'][parent_source] != callback['staged_modules_sha256'][parent_source]
            or session['entry'] != 'monitored_client_session::authorize' or session['source_approval'] != callback['source_entries'][0]
            or session['success'] != ['attested_client_session::delivered', 'monitored_client_session::session_approval',
                                      'exact four successful local frame flushes', 'monitored_signing_callback::Port::joined']
            or session['returning_failure'] != 'monitored_client_session::returning_writes'
            or session['host_probe_successful_service_approvals'] != 0 or session['runtime']['stdout_capabilities'] != 0
            or session['selected_native_monitor_installed'] is not False or session['production_issuer_law_proved'] is not False):
        raise ValueError('monitored client session selects a different client, verifier callback or release contract')
    return {'proof_sha256': RECEIPTS[MONITORED_CLIENT_SESSION], 'entry': session['entry'],
            'links_original_signing_checks_to_released_body': True, 'verified_native_monitor_installation': False}


def selected_owned_duplex(evidence):
    proof = evidence[OWNED_DUPLEX_SESSION]
    parents = (MONITORED_CLIENT_SESSION, MONITORED_SESSION_OWNER, DUPLEX_RESPONSE)
    stage = proof['staged_modules_sha256']
    if (proof['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(proof['tools_sha256'] != evidence[p]['tools_sha256'] for p in parents)
            or stage['duplex_response.rs'] != evidence[DUPLEX_RESPONSE]['staged_modules_sha256']['duplex_response.rs']
            or stage['monitored_session_owner.rs'] != evidence[MONITORED_SESSION_OWNER]['staged_modules_sha256']['monitored_session_owner.rs']
            or (proof['client_producer'], proof['service_producer'], proof['theorem']) !=
               ('owned_duplex_session::authorize', 'owned_duplex_session::serve', 'owned_duplex_session::completed')
            or proof['at_decision_ownership_exceptions'] != 5 or proof['directed_record_opening_premises'] != 2
            or not all(proof[k] is True for k in ('approval_snapshot_after_success_before_first_noise_write',
                       'service_result_independent_of_issuer_history_assumptions', 'requires_complete_relay_segments',
                       'requires_genuine_issuer_history_and_root_enrollment_for_ownership'))
            or proof['verified_operator_release_or_live_hardware'] is not False):
        raise ValueError('owned duplex session selects a different client output, issuer cut or service evidence')
    return {'proof_sha256': RECEIPTS[OWNED_DUPLEX_SESSION], 'theorem': proof['theorem'],
            'issuer_cut_taken_at_successful_approval': True, 'issuer_history_required_for_epoch_ownership': True,
            'live_release_verified': False}


def selected_duplex_traffic(name, service, client, evidence):
    proof = evidence[DUPLEX_TRAFFIC_KEYS]
    native = proof['native']
    arm = native['services'][name]
    boundary = proof['application']
    parents = (DUPLEX_RESPONSE, CLIENT_REQUEST_SEAL, CLIENT_RESPONSE_OPEN, COMPLETE_OPEN, TRANSPORT,
               SOURCE_TRANSPORT_HANDOFF, CLIENT_HANDOFF, SERVICE_HANDOFF)
    verifiers = evidence[DUPLEX_RESPONSE]['tools_sha256']
    native_tools = evidence[CLIENT_REQUEST_SEAL]['tools_sha256']
    expected_tools = {**verifiers, **{k: native_tools[k] for k in ('clang', 'lld', 'qemu')}}
    if (proof['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or proof['tools_sha256'] != expected_tools
            or proof['staged_modules_sha256']['duplex_response.rs'] != evidence[DUPLEX_RESPONSE]['staged_modules_sha256']['duplex_response.rs']
            or native['client_sha256'] != client or arm['elf_sha256'] != service
            or evidence[CLIENT_REQUEST_SEAL]['client_elf_sha256'] != client or evidence[CLIENT_RESPONSE_OPEN]['client_elf_sha256'] != client
            or set(arm['profiles']) != {'cortex-a53', 'max'}
            or set(proof['native_common_kernels']) != {'chacha_block','chacha_apply','poly_key','poly_block','poly_proc','poly_final','poly_finalize'}
            or boundary['theorem'] != 'traffic_application::completed'
            or boundary['same_handshake_slot_correspondence_required'] is not True or boundary['unconditional_key_agreement'] is not False
            or boundary['separate_sender_receiver_numerical_interpretations'] is not True
            or boundary['protocol_handshake_tag_plaintext_bytes'] != 0 or boundary['live_deployment'] is not False
            or boundary['post_request_incoming_preserved'] is not True or boundary['requires_observed_relay_segments'] is not True):
        raise ValueError('duplex traffic proof selects a different client, service, key source or record interpretation')
    writer = evidence[CLIENT_REQUEST_SEAL]
    reader = evidence[CLIENT_RESPONSE_OPEN]
    seal_layout = evidence[TRANSPORT]['same_image_replay']['linked_layout']
    open_layout = evidence[COMPLETE_OPEN]['common_results']['native_symbols']
    for leaf, code in proof['native_common_kernels'].items():
        if (any(code['sha256'] != layout[leaf]['sha256'] for layout in (writer['symbols'], reader['symbols'], seal_layout, open_layout))
                or (code['client'], code['service'], code['bytes']) !=
                   (writer['symbols'][leaf]['pc'], seal_layout[leaf]['pc'], writer['symbols'][leaf]['bytes'])):
            raise ValueError('duplex traffic proof selects different native arithmetic code')
    common = writer['hol_statement_sha256'].keys() & reader['hol_statement_sha256'].keys()
    if (proof['shared_client_hol_statements_sha256'] != {k: writer['hol_statement_sha256'][k] for k in common}
            or any(writer['hol_statement_sha256'][k] != reader['hol_statement_sha256'][k] for k in common)):
        raise ValueError('duplex traffic proof selects different native arithmetic theorems')
    for cpu in arm['profiles'].values():
        for direction, sizes in [('request', [9,61449]), ('response', [10,61450])]:
            row = cpu[direction]
            if row['roundtrips'] != 79 or row['mod64'] != 64 or row['range'] != sizes:
                raise ValueError('duplex traffic proof selects different native record bounds')
    return {'proof_sha256': RECEIPTS[DUPLEX_TRAFFIC_KEYS], 'theorem': boundary['theorem'],
            'requires_same_handshake_key_slots': True, 'preserves_client_receive_interpretation_after_request': True}


def selected_owned_noise(evidence):
    proof = evidence[OWNED_NOISE_EXCHANGE]
    master = evidence[OWNED_DUPLEX_SESSION]
    traffic = evidence[DUPLEX_TRAFFIC_KEYS]
    parents = (OWNED_DUPLEX_SESSION, DUPLEX_TRAFFIC_KEYS)
    staged = proof['staged_modules_sha256']
    if (proof['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or proof['tools_sha256'] != master['tools_sha256']
            or any(proof['tools_sha256'][k] != traffic['tools_sha256'][k] for k in proof['tools_sha256'])
            or staged['owned_duplex_session.rs'] != master['staged_modules_sha256']['owned_duplex_session.rs']
            or staged['traffic.rs'] != traffic['staged_modules_sha256']['traffic.rs']
            or staged['source_transport_handoff.rs'] != traffic['staged_modules_sha256']['source_transport_handoff.rs']
            or (proof['client_producer'], proof['service_producer']) != (master['client_producer'], master['service_producer'])
            or proof['theorems'] != ['owned_noise_exchange::completed', 'owned_noise_exchange::exact']
            or proof['paired_state'] != 'source_transport_handoff::Pair' or proof['ciphertext_arithmetic'] != ['traffic::seal', 'traffic::open']
            or proof['post_send_receive_law'] != 'traffic::unchanged' or proof['directional_compatibility_premises'] != 0
            or (proof['local_slot_correspondences'], proof['local_provider_interpretations']) != (4, 4)
            or proof['at_decision_ownership_exceptions'] != master['at_decision_ownership_exceptions']
            or not all(proof[k] is True for k in ('issuer_decision_snapshot_retained', 'requires_relay_and_reached_digest_agreement',
                                                   'exact_channel_specialization'))):
        raise ValueError('owned Noise exchange selects a different endpoint, key or issuer-history requirement')
    return {'proof_sha256': RECEIPTS[OWNED_NOISE_EXCHANGE], 'theorems': proof['theorems'],
            'requires_local_provider_interpretations': True, 'conditional_on_genuine_handshake_slot_correspondence': True,
            'preserves_decision_time_ownership': True}


def selected_multiplexed_relay(evidence):
    relay = evidence[MULTIPLEXED_RELAY]
    attested = evidence[ATTESTED_SESSION]
    source = 'tee/boundary/src/effects.rs'
    if (relay['tools_sha256'] != attested['tools_sha256']
            or relay['inputs_sha256'][source] != attested['inputs_sha256'][source]
            or relay['staged_modules_sha256']['multiplexed_session_relay.rs'] != relay['inputs_sha256']['proof/multiplexed-session-relay/relay.rs']
            or relay['theorems'] != ['multiplexed_session_relay::peer_prefixes', 'multiplexed_session_relay::read_origin',
                                     'multiplexed_session_relay::batch_projection']
            or relay['requires_correct_connection_association'] is not True
            or relay['requires_fifo_refinement_for_deployed_sockets'] is not True or relay['live_vsock_exercised'] is not False):
        raise ValueError('multiplexed relay selects a different source, byte history or socket qualification')
    return {'proof_sha256': RECEIPTS[MULTIPLEXED_RELAY], 'theorems': relay['theorems'],
            'requires_correct_connection_association': True, 'requires_fifo_refinement_for_deployed_sockets': True}


def selected_receipt_interruption(evidence):
    replay, model = evidence[RECEIPT_INTERRUPTION_REPLAY], evidence[QWEN]
    rows = replay['model_runs']
    callback = replay['fixed_callback']
    if (replay['parents_sha256'] != {QWEN: evidence[APPLICATION]['inputs_sha256'][QWEN], DUPLEX_RESPONSE: RECEIPTS[DUPLEX_RESPONSE]}
            or replay['platform'] != 'x86_64-linux' or replay['authority'] != model['attestation']
            or replay['model'] != model['packed_weights'] or replay['inputs_sha256'][model['test_source']] != model['test_source_sha256']
            or [r['service_receipt_bytes_read'] for r in rows] != [0, 17, 36]
            or any(r['forwarded_receipt_bytes'] != r['service_receipt_bytes_read']
                   or r['client_buffered_receipt_bytes'] != 36 or r['client_return_before_receipt_forward'] is not True
                   or r['client_receipt_flushed'] is not True or r['client_answer'] != '2 + 2 = 4.'
                   or r['handler'] != 'checked model producer' or r['frame_payload_bytes'] != [32, 197, 48, 48, 47, 36, 32]
                   or r['service_returned_success'] is not (r['service_receipt_bytes_read'] == 36)
                   or r['service_eof_reads'] != int(r['service_receipt_bytes_read'] < 36) for r in rows)
            or callback != {'cuts_checked': list(range(37)), 'successful_service_cuts': [36],
                            'all_clients_returned_public_answer': True}):
        raise ValueError('interrupted model replay selects a different checkpoint, receipt cut or client outcome')
    return {'proof_sha256': RECEIPTS[RECEIPT_INTERRUPTION_REPLAY], 'platform': replay['platform'], 'authority': replay['authority'],
            'model_sha256': replay['model']['sha256'], 'receipt_bytes_consumed': [r['service_receipt_bytes_read'] for r in rows],
            'service_succeeded': [r['service_returned_success'] for r in rows]}


def selected_returning_service(evidence):
    service, duplex = evidence[INTERRUPTED_SERVICE_RESPONSE], evidence[DUPLEX_RESPONSE]
    schema = service['report_schema']
    if (service['parents_sha256'] != {DUPLEX_RESPONSE: RECEIPTS[DUPLEX_RESPONSE]}
            or service['tools_sha256'] != duplex['tools_sha256'] or service['service_erasure_sha256'] != duplex['service_erasure_sha256']
            or service['staged_modules_sha256']['duplex_response.rs'] != duplex['staged_modules_sha256']['duplex_response.rs']
            or schema['producer'] != duplex['service_entry'] or schema['unconditional_wrapper'] != 'interrupted_service_response::serve'
            or schema['extraction'] != 'ServiceReturn::response_attempt' or schema['condition'] != 'third emission attempted'
            or schema['states'] != ['WriteStopped', 'ReadStopped', 'InvalidReceipt', 'Confirmed']
            or (schema['actual_handler_relation'], schema['actual_wire_relation'], schema['events_and_deployment']) != ('sealed', 'attempted', 'linked')
            or service['reference_projection_is_actual_receipt_delivery'] is not False
            or service['native_hardware_run'] is not False):
        raise ValueError('returning service selects a different executable, response attempt or receipt classification')
    return {'proof_sha256': RECEIPTS[INTERRUPTED_SERVICE_RESPONSE], 'entry': schema['unconditional_wrapper'],
            'phases': schema['states'], 'records_actual_receipt_bytes': True}


def selected_interrupted_exchange(evidence):
    proof, client, service = (evidence[k] for k in (INTERRUPTED_CLIENT_EXCHANGE, OWNED_NOISE_EXCHANGE, INTERRUPTED_SERVICE_RESPONSE))
    parents = (OWNED_NOISE_EXCHANGE, INTERRUPTED_SERVICE_RESPONSE)
    shared_service = ('interrupted_service_evidence.rs', 'interrupted_service_response.rs')
    if (proof['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or proof['tools_sha256'] != client['tools_sha256'] or proof['tools_sha256'] != service['tools_sha256']
            or any(proof['staged_modules_sha256'][k] != service['staged_modules_sha256'][k] for k in shared_service)
            or proof['staged_modules_sha256']['owned_noise_exchange.rs'] != client['staged_modules_sha256']['owned_noise_exchange.rs']
            or proof['client_producer'] != client['client_producer'] or proof['service_producer'] != 'interrupted_service_response::serve'
            or proof['theorem'] != 'interrupted_client_exchange::authorized' or proof['exact_pair_theorem'] != 'interrupted_client_exchange::on_pair'
            or proof['at_decision_ownership_exceptions'] != client['at_decision_ownership_exceptions']
            or (proof['local_key_slots'], proof['local_provider_interpretations']) != (4, 4)
            or any(proof[k] is not False for k in ('requires_service_success', 'requires_service_receipt_delivery', 'requires_receipt_digest_agreement'))
            or proof['response_frame_fully_written'] is not True or proof['issuer_decision_snapshot_retained'] is not True):
        raise ValueError('interrupted exchange selects a different client authorization, service return or traffic premise')
    return {'proof_sha256': RECEIPTS[INTERRUPTED_CLIENT_EXCHANGE], 'theorem': proof['theorem'], 'exact_pair_theorem': proof['exact_pair_theorem'],
            'requires_service_receipt_delivery': False, 'requires_service_success': False, 'requires_local_provider_interpretations': True}


def selected_relayed_handler(evidence):
    proof = evidence[RELAYED_HANDLER_OUTPUT]
    client, relay, replay = (evidence[k] for k in (INTERRUPTED_CLIENT_EXCHANGE, MULTIPLEXED_RELAY, RECEIPT_INTERRUPTION_REPLAY))
    staged = proof['staged_modules_sha256']
    parents = (INTERRUPTED_CLIENT_EXCHANGE, MULTIPLEXED_RELAY, RECEIPT_INTERRUPTION_REPLAY)
    if (proof['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or proof['tools_sha256'] != client['tools_sha256'] or proof['tools_sha256'] != relay['tools_sha256']
            or any(staged[k] != client['staged_modules_sha256'][k] for k in ('interrupted_client_exchange.rs', 'effects.rs', 'owned_duplex_session.rs'))
            or staged['multiplexed_session_relay.rs'] != relay['staged_modules_sha256']['multiplexed_session_relay.rs']
            or (proof['client_producer'], proof['service_producer']) != (client['client_producer'], client['service_producer'])
            or proof['theorems'] != ['relayed_handler_output::released', 'relayed_handler_output::handler', 'relayed_handler_output::distinct_releases']
            or proof['development_model_receipt_bytes_consumed'] != [r['service_receipt_bytes_read'] for r in replay['model_runs']]
            or proof['service_success_premise'] is not False or proof['service_event_count_premise'] is not False
            or not all(proof[k] is True for k in ('returns_classified_by_receipt_count_and_digest', 'unique_in_window_write_for_terminal_read',
                                                   'requires_connection_association', 'requires_concrete_handshake_and_provider_binding'))):
        raise ValueError('relayed handler output selects a different connection, response origin or service return classification')
    return {'proof_sha256': RECEIPTS[RELAYED_HANDLER_OUTPUT], 'theorems': proof['theorems'], 'service_success_premise': False,
            'requires_connection_association': True, 'requires_concrete_handshake_and_provider_binding': True,
            'development_model_receipt_bytes_consumed': proof['development_model_receipt_bytes_consumed']}


def selected_packet_auth_cost(evidence):
    cost = evidence[PACKET_AUTH_COST]
    packet = evidence[LENGTH_DUMMY]['packet']
    budget = 'proof/noise-packets/application_call_budget_evidence.json'
    parents = {p: RECEIPTS[p] for p in (PACKET_MATH, LENGTH_DUMMY, QUERY_DRIVER)}
    parents[budget] = hashlib.sha256((gate.ROOT / budget).read_bytes()).hexdigest()
    directions = ('initiator_receives', 'responder_receives')
    if (cost['parents_sha256'] != parents or cost['game_sha256'] != packet['game_sha256']
            or cost['cryptoverif_sha256'] != packet['tool_sha256'] or cost['library_sha256'] != packet['library_sha256']
            or cost['conclusions_sha256'] != cost['inputs_sha256']['proof/packet-authentication-cost/conclusions.json']
            or set(cost['expression_sha256']) != set(directions) or len(set(cost['expression_sha256'].values())) != 2
            or any(cost['polynomial_identities'][k] != {'call_variables': 35, 'coefficient_and_leaf_sort': 'Real',
                                                       'monomials': 40, 'outcome': 'unsat'} for k in directions)):
        raise ValueError('packet authentication price selects a different game, direction or resource expression')
    return {'proof_sha256': RECEIPTS[PACKET_AUTH_COST], 'game_sha256': cost['game_sha256'],
            'receive_expression_sha256': cost['expression_sha256'], 'requires_full_game_law_and_primitive_bounds': True}


def selected_causal_record_auth(evidence):
    proof, traffic = evidence[CAUSAL_RECORD_AUTH], evidence[DUPLEX_TRAFFIC_KEYS]
    if (proof['parents_sha256'] != {DUPLEX_TRAFFIC_KEYS: RECEIPTS[DUPLEX_TRAFFIC_KEYS]}
            or proof['tools_sha256'] != {k: traffic['tools_sha256'][k] for k in ('verus','rust_verify','vstd.vir','z3')}
            or proof['staged_modules_sha256']['traffic.rs'] != traffic['staged_modules_sha256']['traffic.rs']
            or proof['source_bindings'] != ['causal_record_source::emitted', 'causal_record_source::opened']
            or (proof['traffic_key_bytes'],proof['numerical_nonce'],proof['numerical_ad_bytes']) != (32,0,0)
            or proof['per_key_caps'] != ['encryption calls', 'opening calls including rejection', 'exposure calls']
            or proof['nonce_respecting_source_required_for_standard_bound'] is not True
            or any(proof[k] is not False for k in ('computational_integrity_bound_proved',
                                                   'physical_history_completeness_proved','projected_requests_include_recorded_replies'))):
        raise ValueError('causal record authentication selects a different key domain, chronology or integrity premise')
    return {'proof_sha256': RECEIPTS[CAUSAL_RECORD_AUTH], 'source_bindings': proof['source_bindings'],
            'per_key_caps': proof['per_key_caps'], 'requires_history_completeness': True}


def selected_active_records(evidence):
    proof, parent = evidence[ACTIVE_RECORD_EXCHANGE], evidence[INTERRUPTED_CLIENT_EXCHANGE]
    if (proof['parents_sha256'] != {INTERRUPTED_CLIENT_EXCHANGE: RECEIPTS[INTERRUPTED_CLIENT_EXCHANGE]}
            or proof['tools_sha256'] != parent['tools_sha256']
            or any(proof['staged_modules_sha256'][k] != parent['staged_modules_sha256'][k]
                   for k in ('effects.rs','owned_duplex_session.rs','interrupted_service_response.rs'))
            or proof['producer'] != {'client': parent['client_producer'], 'service': parent['service_producer']}
            or proof['theorem'] != 'active_record_exchange::authorized' or proof['numerical_open'] != 'active_record_exchange::raw_open'
            or proof['always_bound'] != ['client emitted request', 'client accepted response']
            or proof['on_third_emission'] != ['service accepted request', 'service sealed response']
            or any(proof[k] is not False for k in ('fifo_relay_required', 'application_record_equality_required',
                                                   'positive_service_return_required', 'global_freshness_or_forgery_conclusion'))):
        raise ValueError('active record exchange selects a different source, record or delivery requirement')
    return {'proof_sha256': RECEIPTS[ACTIVE_RECORD_EXCHANGE], 'theorem': proof['theorem'],
            'exact_pair_theorem': proof['exact_pair_theorem'], 'fifo_relay_required': False,
            'requires_paired_noise_and_local_provider_contracts': True}


def selected_packet_auth_origin(evidence):
    origin, cost = evidence[PACKET_AUTH_ORIGIN], evidence[PACKET_AUTH_COST]
    scheduler = 'proof/noise-packets/response_origin_uniqueness_evidence.json'
    parents = {p: RECEIPTS[p] for p in (OWNED_NOISE_EXCHANGE, LENGTH_DUMMY, PACKET_AUTH_COST)}
    parents[scheduler] = hashlib.sha256((gate.ROOT / scheduler).read_bytes()).hexdigest()
    event_module = origin['inputs_sha256']['proof/packet-authentication-origin/events.rs']
    if (origin['parents_sha256'] != parents or origin['tools_sha256'] != cost['tools_sha256']
            or origin['endpoint']['module_sha256'] != event_module or origin['game']['game_sha256'] != cost['game_sha256']
            or any(origin['game']['query_expression_sha256'][k] != v for k,v in cost['expression_sha256'].items())
            or origin['whole_run_ordered'] is not False or origin['chronology_requires_prefix_counts'] is not True
            or origin['requires_same_execution_cv_occurrences_and_addressed_scheduler_rows'] is not True
            or origin['local_context_alias_alternative'] is not True or origin['deployment_bound'] is not False):
        raise ValueError('packet authentication origin selects a different occurrence, game or ordering claim')
    return {'proof_sha256': RECEIPTS[PACKET_AUTH_ORIGIN], 'event_module_sha256': event_module,
            'whole_run_ordered': False, 'chronology_requires_prefix_counts': True}


def selected_application_auth_bound(evidence):
    bound, source, origin, cost = (evidence[k] for k in
                                  (APPLICATION_AUTH_BOUND, ACTIVE_RECORD_EXCHANGE, PACKET_AUTH_ORIGIN, PACKET_AUTH_COST))
    parents = (ACTIVE_RECORD_EXCHANGE, PACKET_AUTH_ORIGIN, PACKET_AUTH_COST)
    stage = bound['staged_modules_sha256']
    if (bound['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(bound['tools_sha256'] != e['tools_sha256'] for e in (source, origin, cost))
            or bound['game_sha256'] != cost['game_sha256'] or bound['expression_sha256'] != cost['expression_sha256']
            or stage['active_record_exchange.rs'] != source['staged_modules_sha256']['active_record_exchange.rs']
            or stage['packet_events.rs'] != origin['endpoint']['module_sha256']
            or stage['cv_tickets.rs'] != cost['inputs_sha256']['proof/packet-authentication-cost/tickets.rs']
            or bound['theorems'] != ['application_authentication::application','application_authentication_bound::population',
                                     'application_authentication_bound::priced']
            or not all(bound[k] is True for k in ('full_game_weight_for_both_queries','multiple_releases_per_trial',
                                                  'requires_law_embedding_and_covered_game_costs','full_run_match_may_be_later'))
            or bound['production_probability'] is not None):
        raise ValueError('application authentication bound selects a different endpoint, event, probability or population')
    return {'proof_sha256': RECEIPTS[APPLICATION_AUTH_BOUND], 'theorem': bound['theorems'][-1],
            'requires_law_embedding_and_covered_game_costs': True, 'production_probability': None}


def selected_source_record_integrity(evidence):
    joint, endpoints, game = (evidence[k] for k in (SOURCE_RECORD_INTEGRITY, ACTIVE_RECORD_EXCHANGE, CAUSAL_RECORD_AUTH))
    parents = (ACTIVE_RECORD_EXCHANGE, CAUSAL_RECORD_AUTH)
    if (joint['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or joint['tools_sha256'] != endpoints['tools_sha256'] or joint['tools_sha256'] != game['tools_sha256']
            or joint['staged_modules_sha256']['active_record_exchange.rs'] != endpoints['staged_modules_sha256']['active_record_exchange.rs']
            or joint['staged_modules_sha256']['causal_record_authentication.rs'] != game['staged_modules_sha256']['causal_record_authentication.rs']
            or joint['attribution'] != 'source_record_integrity::attribute' or joint['fixed_budget'] != 'source_record_integrity::fixed_budget'
            or joint['materialization'] != 'source_record_ledger::ledger' or joint['uniform_or_secret_keys_assumed'] is not False
            or joint['numerical_failure_probability_claimed'] is not False):
        raise ValueError('source record integrity selects a different endpoint, past query history or key assumption')
    return {'proof_sha256': RECEIPTS[SOURCE_RECORD_INTEGRITY], 'theorem': joint['attribution'],
            'conditional_on_faithful_call_order_and_coverage': True}


def selected_native_packet_events(name, service, client, evidence):
    proof, relay = evidence[NATIVE_PACKET_EVENTS], evidence[NATIVE_RELAY]
    parents = (PAIRED_PEERS, PAIRED_MODEL, NATIVE_RELAY, APPLICATION_AUTH_BOUND)
    schedules = {cpu + '/' + case: run['relay_sha256'] for cpu, cases in relay['schedules'].items()
                 for case, run in cases.items()}
    images = proof['native_image_sha256']
    model = proof['schedules']['max/model-answer']
    if (proof['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or images != relay['native_image_sha256'] or images['client_sha256'] != client
            or images['service_sha256'][name] != service
            or {k: v['relay_sha256'] for k, v in proof['schedules'].items()} != schedules
            or proof['counts']['routed_earlier_sends'] != 24 or proof['counts']['rejected_opens'] != 4
            or name not in model['completed_model_returns'] or proof['event_order'] != 'addressed scheduler replay'
            or proof['fixture_real_messages'] is not True or proof['complete_native_interleaving_measured'] is not False
            or proof['deployment_law_established'] is not False):
        raise ValueError('native packet events select different images, relay history or sampling scope')
    return {'proof_sha256': RECEIPTS[NATIVE_PACKET_EVENTS], 'selected_model_events_sha256': model['event_fields_sha256'],
            'record_calls_in_fixture_corpus': proof['counts']['record_calls'], 'deployment_law_established': False}


def selected_native_client_record_sites(client, evidence):
    record = evidence[NATIVE_CLIENT_RECORD_SITES]
    seal, opening = (evidence[p] for p in (CLIENT_REQUEST_SEAL, CLIENT_RESPONSE_OPEN))
    parents = (CLIENT_APPLICATION_VERDICT, CLIENT_HANDOFF, CLIENT_REQUEST_SEAL, CLIENT_RESPONSE_OPEN)
    sites = record['sites']
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or record['selected_client_sha256'] != client
            or any(seal['tools_sha256'][k] != v for k,v in record['tools_sha256'].items())
            or sites['seal_entry'] != seal['interface']['entry'] or sites['open_entry'] != opening['call']['open']
            or record['control_flow']['ordinary_return_sequences'] !=
                [[], ['seal'], ['seal', 'open', 'accepted'], ['seal', 'open', 'rejected']]
            or record['requires_live_admission_and_history_completeness'] is not True
            or record['fresh_nitro_attestation_tested'] is not False):
        raise ValueError('native client record sites select a different call, client, or execution scope')
    return {'proof_sha256': RECEIPTS[NATIVE_CLIENT_RECORD_SITES], 'seal_call': sites['seal_call'],
            'open_call': sites['open_call'], 'requires_live_admission_and_history_completeness': True}


def selected_packet_scheduler_resources(evidence):
    record, cost = evidence[PACKET_SCHEDULER_RESOURCES], evidence[PACKET_AUTH_COST]
    ports = ['c_N_init_recv', 'c_N_init_send_config', 'c_N_resp_recv', 'c_N_resp_send_config',
             'c_config_initiator', 'c_init2resp_recv', 'c_resp2init_recv']
    if (record['parents_sha256'] != cost['parents_sha256'] | {PACKET_AUTH_COST: RECEIPTS[PACKET_AUTH_COST]}
            or record['game_sha256'] != cost['game_sha256'] or record['charged_ports'] != ports
            or record['replication_order'] != ['n_C', 'n_M', 'n_S']
            or {q: values['expression_sha256'] for q, values in record['numerical_vectors'].items()} != cost['expression_sha256']):
        raise ValueError('packet scheduler resources select a different game, quota or directional cost')
    return {'proof_sha256': RECEIPTS[PACKET_SCHEDULER_RESOURCES], 'charged_ports': ports,
            'requires_governed_scheduler_or_equivalent_uniform_bounds': True}


def selected_service_request_open(evidence):
    record = evidence[SERVICE_REQUEST_OPEN_PREFIX]
    parent = evidence[ACTIVE_RECORD_EXCHANGE]
    if (record['parents_sha256'] != {ACTIVE_RECORD_EXCHANGE: RECEIPTS[ACTIVE_RECORD_EXCHANGE]}
            or record['tools_sha256'] != parent['tools_sha256']
            or record['constructor'] != 'service_request_open_prefix::serve'
            or record['source_entry'] != 'interrupted_service_response::serve_retaining'
            or record['return_relation'] != 'service_request_open_prefix::captured'
            or record['channel_log_relation'] != 'service_request_open_prefix::coherent'
            or record['numerical_open'] != 'service_request_open_prefix::numerical'
            or record['same_response_witness'] != 'service_request_open_prefix::same_response'
            or record['unchanged_client_and_service_return'] is not True
            or any(record[k] is not False for k in ('requires_response_emission','requires_handler_call',
                                                    'requires_well_formed_plaintext','requires_peer_pair_or_relay'))):
        raise ValueError('service request opening selects a different retained call or precondition')
    return {'proof_sha256': RECEIPTS[SERVICE_REQUEST_OPEN_PREFIX], 'constructor': record['constructor'],
            'requires_response_emission': False}


def selected_authentication_coverage(evidence):
    coverage, bound = evidence[AUTHENTICATION_COVERAGE], evidence[APPLICATION_AUTH_BOUND]
    scope = coverage['scope']
    parent_stage = json.dumps(bound['staged_modules_sha256'],sort_keys=True,separators=(',', ':')).encode()
    if (coverage['parents_sha256'] != {APPLICATION_AUTH_BOUND: RECEIPTS[APPLICATION_AUTH_BOUND]}
            or coverage['tools_sha256'] != bound['tools_sha256']
            or coverage['parent_stage_sha256'] != hashlib.sha256(parent_stage).hexdigest()
            or scope['theorem'] != 'coverage_source::partial_application'
            or scope['unmatched_censored_verified'] != 'coverage_transport::censored_mass'
            or scope['directional_cost_weight'] != scope['game_weight']
            or scope['integer_conversion_divisor'] != scope['game_weight']
            or scope['conditional_probability_denominator'] != scope['selected_native_weight']
            or scope['column_occupancy_limit'] != 'game_row_weight * A'
            or scope['directions'] != {'response': 'initiator_receives', 'request': 'responder_receives'}
            or scope['production_probability'] is not None):
        raise ValueError('partial authentication coverage selects a different population or failure accounting')
    return {'proof_sha256': RECEIPTS[AUTHENTICATION_COVERAGE], 'theorem': scope['theorem'],
            'charges_unmatched_selected_mass': True, 'production_probability': None}


def selected_native_client_provider_prefixes(client, evidence):
    item = evidence[NATIVE_CLIENT_PROVIDER_PREFIXES]
    original, resources = evidence[NATIVE_CLIENT_RECORD_SITES], evidence[PACKET_SCHEDULER_RESOURCES]
    parents = (NATIVE_CLIENT_RECORD_SITES, PACKET_SCHEDULER_RESOURCES)
    scope, phases = item['scope'], item['selected_phases']
    selected = original['sites']
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or item['selected_client_sha256'] != client
            or item['tools_sha256'] != resources['tools_sha256'] or item['capstone'] != original['capstone']
            or item['parent_native_traces_admitted'] != sum(len(cases) for cases in original['executions'].values())
            or any(phases.get(selected[site]) != [phase] for site, phase in (
                ('seal_entry', 'seal_enter'), ('seal_return', 'seal_return'),
                ('open_entry', 'open_enter'), ('open_return', 'open_return')))
            or item['theorems'] != ['prefix_balance', 'account', 'certify']
            or scope != {'finite_prefix': True, 'interleaved_invocations': True,
                         'ordinary_helper_call_discipline': True, 'requires_faithful_owner_and_edges': True,
                         'detects_divergence': False, 'deployment_law_established': False}):
        raise ValueError('native provider prefixes select a different client, call phase or execution scope')
    return {'proof_sha256': RECEIPTS[NATIVE_CLIENT_PROVIDER_PREFIXES], 'theorem': 'prefix_balance',
            'tracks_outstanding_adapter_and_snow_calls': True, 'requires_faithful_owner_and_edges': True}


def selected_paused_native_client(client, evidence):
    item, native = evidence[PAUSED_NATIVE_CLIENT], evidence[NATIVE_CLIENT_RECORD_SITES]
    phases = evidence[NATIVE_CLIENT_PROVIDER_PREFIXES]['selected_phases']
    if (item['parents_sha256'] != {NATIVE_CLIENT_RECORD_SITES: RECEIPTS[NATIVE_CLIENT_RECORD_SITES]}
            or item['selected_client_sha256'] != client or item['tools_sha256'] != native['tools_sha256']
            or set(item['executions']) != set(native['executions'])
            or (item['baseline_runs'], item['peer_gated_runs'], item['emulator_gated_runs']) != (2, 2, 2)):
        raise ValueError('paused native client selects a different client or emulator')
    for run in item['executions'].values():
        by_name = {row['site']: row['pc'] for row in run['emulator_holds']}
        if (any(by_name.get(site) != native['sites'][site] or phases.get(by_name[site]) != [phase]
                for site, phase in (('seal_entry', 'seal_enter'), ('open_entry', 'open_enter'),
                                    ('seal_return', 'seal_return'), ('open_return', 'open_return')))
                or [r['response_wire_bytes_consumed'] for r in run['natural_read_holds']] != [0, 2, 4, 11, 35]
                or any(r['peer_open'] is not True or r['unfinished_recvfrom'] is not True
                       or r['receipt_bytes'] != 0 or r['guest_result_bytes'] != 0 for r in run['natural_read_holds'])
                or run['identical_completion_across_three_runs']['complete_status'] is not True):
            raise ValueError('paused native client selects a different hold or completion')
    return {'proof_sha256': RECEIPTS[PAUSED_NATIVE_CLIENT], 'emulated_post_approval': True,
            'partial_response_bytes': [0, 2, 4, 11, 35]}


def selected_native_service_record_sites(name, service, evidence):
    item = evidence[NATIVE_SERVICE_RECORD_SITES]
    parents = (ACCEPTED_REQUEST, PAIRED_MODEL, SERVICE_RECEIPT, SERVICE_HANDOFF)
    common = ['open', 'accepted', 'typed']
    tail = ['encode', 'seal', 'seal_length_ok', 'write', 'read_receipt', 'hash', 'compare']
    gates = item['graph']['ordinary_decision_histories']['gate_accept']
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['service_images_sha256'][name] != service
            or item['earlier_model_answer_model_sha256'] != evidence[PAIRED_MODEL]['model_sha256']
            or any(evidence[ACCEPTED_REQUEST]['tools_sha256'].get(k) != v for k, v in item['tools_sha256'].items())
            or gates != [common + tail, common + ['model'] + tail]
            or item['direct_runtime_cases'] != 52 or item['reached_model_entry_in_this_replay'] is not True
            or item['completed_model_inference_in_this_replay'] is not False
            or item['actual_vsock_or_operator_release'] is not False):
        raise ValueError('native service record sites select a different service, model or receipt path')
    return {'proof_sha256': RECEIPTS[NATIVE_SERVICE_RECORD_SITES], 'service_elf_sha256': service,
            'receipt_requires_returned_seal_and_comparison': True, 'emulated_post_handshake': True}


def selected_optimal_authentication_coverage(evidence):
    item, parent = evidence[OPTIMAL_AUTHENTICATION_COVERAGE], evidence[AUTHENTICATION_COVERAGE]
    article = 'proof/application-authentication-coverage/coverage.rs'
    calculator = 'proof/application-authentication-coverage/evaluate.py'
    if (item['parents_sha256'] != {AUTHENTICATION_COVERAGE: RECEIPTS[AUTHENTICATION_COVERAGE]}
            or item['tools_sha256'] != parent['tools_sha256']
            or item['inputs_sha256'][article] != parent['staged_sha256']['coverage_transport.rs']
            or item['inputs_sha256'][calculator] != parent['inputs_sha256'][calculator]
            or item['verified_theorems'] != ['account', 'weak_duality', 'optimal', 'tickets', 'minimum_bound']
            or item['population_or_cryptographic_assumptions_discharged'] is not False):
        raise ValueError('optimal authentication coverage selects a different article, calculator or population scope')
    return {'proof_sha256': RECEIPTS[OPTIMAL_AUTHENTICATION_COVERAGE], 'theorem': 'minimum_bound',
            'fixed_finite_populations': True, 'production_probability': None}


def selected_pending_packet_activations(evidence):
    item, parent = evidence[PENDING_PACKET_ACTIVATIONS], evidence[PACKET_SCHEDULER_RESOURCES]
    if (item['parents_sha256'] != {PACKET_SCHEDULER_RESOURCES: RECEIPTS[PACKET_SCHEDULER_RESOURCES]}
            or item['tools_sha256'] != parent['tools_sha256'] or item['game_sha256'] != parent['game_sha256']
            or item['charged_ports'] != parent['charged_ports']
            or item['actual_backend_calls'] != ['g.first(call)', 'g.respond(call,peer)', 'g.apply(call,input)']
            or item['host_vectors']['ordinary'] != item['host_vectors']['joined']
            or not item['host_vectors']['joined'] or item['checked_governed_edges'] != 20
            or item['scope'] != {'population_theorem': 'mixed_authentication_mass', 'max_outstanding_per_scheduler': 1,
                                 'requires_full_game_law': True, 'production_probability': None}):
        raise ValueError('pending packet activations select a different backend, game, quota or compiled fixture')
    return {'proof_sha256': RECEIPTS[PENDING_PACKET_ACTIVATIONS], 'max_outstanding_per_scheduler': 1,
            'requires_sequential_governed_scheduler': True, 'population_theorem': item['scope']['population_theorem']}


def selected_client_access_monitor(client, evidence):
    monitor = evidence[CLIENT_ACCESS_MONITOR]
    prefixes, native = evidence[NATIVE_CLIENT_PROVIDER_PREFIXES], evidence[NATIVE_CLIENT_RECORD_SITES]
    parents = (NATIVE_CLIENT_PROVIDER_PREFIXES, NATIVE_CLIENT_RECORD_SITES)
    scope = monitor['scope']
    if (monitor['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or monitor['client_sha256'] != client or monitor['cfg_sha256'] != prefixes['cfg_sha256']
            or monitor['tools_sha256'] != prefixes['tools_sha256'] or monitor['native_tools_sha256'] != native['tools_sha256']
            or monitor['shared_error_pc'] != native['sites']['crypto_error_block']
            or monitor['incoming_marks_at_shared_error'] != [0, 12]
            or scope != {'theorem': 'observed_balance', 'public_inputs': ['Schedule(slot)', 'Access(instruction address)'],
                         'requires_faithful_fetches_and_switches': True, 'app_invocations_per_slot': 1,
                         'requires_qualified_client_and_helper_discipline': True, 'deployed_observer_qualified': False}):
        raise ValueError('client access monitor selects a different client, public input or observation boundary')
    return {'proof_sha256': RECEIPTS[CLIENT_ACCESS_MONITOR], 'theorem': scope['theorem'],
            'public_inputs': scope['public_inputs'], 'requires_faithful_fetches_and_switches': True,
            'deployed_observer_qualified': False}


def selected_online_authentication_coverage(evidence):
    item = evidence[ONLINE_AUTHENTICATION_COVERAGE]
    parents = (OPTIMAL_AUTHENTICATION_COVERAGE, PACKET_AUTH_ORIGIN, ATTESTED_SESSION)
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['tools_sha256'] != evidence[OPTIMAL_AUTHENTICATION_COVERAGE]['tools_sha256']
            or item['game_sha256'] != evidence[PACKET_AUTH_ORIGIN]['game']['game_sha256']
            or item['theorems'] != ['upper', 'optimal', 'restore', 'conditional_reward']
            or item['scope'] != 'one pre-reply public cohort reservation with independent conditional completions'
            or item['crypto_cost_game_weight'] != 'original complete game weight'
            or item['new_deployment_assumptions_discharged'] is not False):
        raise ValueError('online authentication coverage selects a different population, cut or cost')
    return {'proof_sha256': RECEIPTS[ONLINE_AUTHENTICATION_COVERAGE], 'theorem': 'optimal',
            'one_pre_reply_reservation': True, 'requires_independent_conditional_completions': True,
            'production_probability': None}


def selected_two_client_access_observation(client, evidence):
    item, monitor = evidence[TWO_CLIENT_ACCESS_OBSERVATION], evidence[CLIENT_ACCESS_MONITOR]
    parents = (CLIENT_ACCESS_MONITOR, PAUSED_NATIVE_CLIENT, PAIRED_PEERS)
    scope = item['scope']
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['client_sha256'] != client or item['certificate_sha256'] != monitor['certificate_sha256']
            or item['native_tools_sha256'] != monitor['native_tools_sha256']
            or item['runner_sha256'] != evidence[PAUSED_NATIVE_CLIENT]['runner_sha256']
            or item['strict_monitor_obligations'] != monitor['strict_verus']
            or set(item['profiles']) != set(monitor['executions'])
            or scope != {'local_controller_serializes_guest_execution': True, 'simultaneously_live_guests_per_cpu': 2,
                         'post_approval_fixture': True, 'fresh_nitro_approval': False, 'operational_observer_qualified': False}):
        raise ValueError('two-client access observation selects a different client, observer or execution scope')
    for run in item['profiles'].values():
        cuts = {s['cut']: s for s in run['checkpoints']}
        if (len(run['public_word']) != len(run['emissions'])
                or cuts['both encrypt calls outstanding']['checked_held_pcs'] != ['0x5149bc', '0x5149bc']
                or cuts['both decrypt calls outstanding']['checked_held_pcs'] != ['0x514538', '0x514538']):
            raise ValueError('two-client access observation misses a live native hold')
    return {'proof_sha256': RECEIPTS[TWO_CLIENT_ACCESS_OBSERVATION], 'simultaneously_live_guests_per_cpu': 2,
            'operational_observer_qualified': False}


def selected_multiround_authentication_coverage(evidence):
    item, one = evidence[MULTIROUND_AUTHENTICATION_COVERAGE], evidence[ONLINE_AUTHENTICATION_COVERAGE]
    expected_scope = {'full_game_cost_applications': 1, 'policy_inputs_public': True,
                      'requires_fixed_prefix_marginals': True, 'requires_terminal_conditional_independence': True,
                      'uniform_deployment_bound': False, 'directional_cost_expressions': 2,
                      'requires_completed_public_feedback': True, 'actions_control_external_game_feedback': False}
    if (item['parents_sha256'] != {ONLINE_AUTHENTICATION_COVERAGE: RECEIPTS[ONLINE_AUTHENTICATION_COVERAGE]}
            or item['tools_sha256'] != one['tools_sha256'] or item['game_sha256'] != one['game_sha256']
            or item['theorems'] != ['monotone', 'backward'] or item['scope'] != expected_scope):
        raise ValueError('multiround authentication coverage selects a different game, policy or cost scope')
    return {'proof_sha256': RECEIPTS[MULTIROUND_AUTHENTICATION_COVERAGE], 'theorem': 'backward',
            'full_game_cost_applications': 1, 'uniform_deployment_bound': False}


def selected_native_overlap_projection(client, evidence):
    bound = evidence[NATIVE_OVERLAP_PROJECTION]
    monitor, pair, backend = (evidence[p] for p in (CLIENT_ACCESS_MONITOR, TWO_CLIENT_ACCESS_OBSERVATION,
                                                     PENDING_PACKET_ACTIVATIONS))
    parents = (TWO_CLIENT_ACCESS_OBSERVATION, CLIENT_ACCESS_MONITOR, PENDING_PACKET_ACTIVATIONS)
    if (bound['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or bound['native_client_sha256'] != client or bound['native_certificate_sha256'] != monitor['certificate_sha256']
            or bound['game_sha256'] != backend['game_sha256'] or bound['tools_sha256'] != backend['tools_sha256']
            or set(bound['profiles']) != set(pair['profiles']) or bound['theorems'][-1] != 'two_required'
            or bound['scope'] != {'synchronous_backend_lower_bound_at_exact_cuts': 2, 'pair_consistent_filter': True,
                                  'single_backend_cut_discrepancy_lower_bound': 1, 'public_queues_permitted': True,
                                  'security_advantage_derived': False}):
        raise ValueError('native overlap projection selects a different backend, public observer or count comparison')
    for cpu, measured in bound['profiles'].items():
        cuts = {row['cut']: row for row in pair['profiles'][cpu]['checkpoints']}
        if any((row['word_length'], row['held_pcs']) != (cuts[name]['public_word_length'], cuts[name]['checked_held_pcs'])
               for name, row in measured['cuts'].items()):
            raise ValueError('native overlap projection selects a different measured cut')
    return {'proof_sha256': RECEIPTS[NATIVE_OVERLAP_PROJECTION], 'theorem': 'two_required',
            'synchronous_backend_lower_bound_at_exact_cuts': 2, 'security_advantage_derived': False}


def selected_overlapping_packet_arbiter(evidence):
    arbiter, backend = evidence[OVERLAPPING_PACKET_ARBITER], evidence[PENDING_PACKET_ACTIVATIONS]
    parents = (PENDING_PACKET_ACTIVATIONS, STOPPED_PUBLIC_OBSERVER, NATIVE_RELAY, PAIRED_PEERS)
    scope = arbiter['scope']
    if (arbiter['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or arbiter['game_sha256'] != backend['game_sha256'] or arbiter['tools_sha256'] != backend['tools_sha256']
            or arbiter['charged_ports'] != backend['charged_ports'] or scope['max_in_flight_backend'] != 1
            or scope['public_policy'] != {'entry': 'Causal::turn', 'common_fixed_seed': True,
                                          'inputs': ['prior queue-management marks', 'seed']}
            or scope['actual_backend_transcript_segment'] != 'backend_segment'
            or scope['max_pending_per_owner'] != 1 or scope['cross_owner_fifo'] is not False
            or scope['unconditional_commutation'] is not False or scope['production_probability'] is not None
            or scope['native_hidden_service_order'] is not None):
        raise ValueError('overlapping packet arbiter selects a different game, backend or order assumption')
    return {'proof_sha256': RECEIPTS[OVERLAPPING_PACKET_ARBITER], 'max_in_flight_backend': 1,
            'public_entry': scope['public_policy']['entry'], 'preserves_owner_reply': True, 'native_hidden_service_order': None, 'production_probability': None}


def selected_blocked_client_continuations(evidence):
    item = evidence[BLOCKED_CLIENT_CONTINUATIONS]
    pair, monitor = evidence[TWO_CLIENT_ACCESS_OBSERVATION], evidence[CLIENT_ACCESS_MONITOR]
    parents = (TWO_CLIENT_ACCESS_OBSERVATION, PAUSED_NATIVE_CLIENT, CLIENT_ACCESS_MONITOR)
    profiles = item['profiles']
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['client_sha256'] != monitor['client_sha256'] or item['runner_sha256'] != pair['runner_sha256']
            or item['native_tools_sha256'] != pair['native_tools_sha256']
            or item['certificate_sha256'] != monitor['certificate_sha256']
            or item['strict_monitor_obligations'] != monitor['strict_verus']
            or set(profiles) != {'max', 'cortex-a53'} or profiles['max'] != profiles['cortex-a53']
            or item['scope'] != {'held_by': 'unfinished native recvfrom', 'simultaneously_live_guests': 2,
                                 'continuation_after_other_exit': True, 'joint_wall_clock_law': None,
                                 'deployed_observer_qualified': False, 'production_probability': None}):
        raise ValueError('blocked client continuation selects a different runner, observer or scope')
    row = profiles['max']
    cut, cases = row['cut'], row['continuations']
    if (cut['waiting'] != {'received': 87, 'sent': 82, 'pending_read_length': 1,
                           'private_result_ready': False, 'receipt_bytes': 0}
            or len(cut['watched_word']) != len(row['emissions_through_cut']) or len(cut['watched_word']) != 36
            or set(cases) != {'complete', 'close', 'corrupt'}
            or cases['complete']['result']['receipt_bytes'] != 36
            or cases['close']['result']['private_error'] != 3 or cases['corrupt']['result']['private_error'] != 1):
        raise ValueError('blocked client continuation has a different cut or terminal result')
    return {'proof_sha256': RECEIPTS[BLOCKED_CLIENT_CONTINUATIONS], 'common_public_messages': 36,
            'unanswered_receive_bytes': 1, 'other_client_completed': True, 'production_probability': None}


def selected_client_body_stop_observer(evidence):
    result = evidence[CLIENT_BODY_STOP_OBSERVER]
    native, monitor = evidence[BLOCKED_CLIENT_CONTINUATIONS], evidence[CLIENT_ACCESS_MONITOR]
    parents = (BLOCKED_CLIENT_CONTINUATIONS, CLIENT_ACCESS_MONITOR, CLIENT_HANDOFF)
    scope = result['scope']
    if (result['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or result['runner_sha256'] != native['runner_sha256'] or result['client_sha256'] != monitor['client_sha256']
            or result['native_tools_sha256'] != native['native_tools_sha256'] or result['tools_sha256'] != monitor['tools_sha256']
            or result['earlier_certificate_sha256'] != monitor['certificate_sha256']
            or result['graph']['antecedent_pcs'] != ['0x3842a4', '0x3842c8']
            or result['profiles']['max'] != result['profiles']['cortex-a53']
            or result['profiles']['max']['close']['mark_suffix'] != [0, 13]
            or scope != {'new_site': '0x38432c', 'watched_locations': 14, 'native_phase_at_stop': 5,
                         'later_cipher_marks_for_this_invocation': 0, 'discriminates_eof_from_other_io_errors': False,
                         'deployed_observer_qualified': False}):
        raise ValueError('response-body stop observer selects a different native image, edge or scope')
    return {'proof_sha256': RECEIPTS[CLIENT_BODY_STOP_OBSERVER], 'body_error_site': scope['new_site'],
            'body_stop_marker': 13, 'deployed_observer_qualified': False}


def selected_blocked_client_packet_replay(evidence):
    item, native = evidence[BLOCKED_CLIENT_PACKET_REPLAY], evidence[BLOCKED_CLIENT_CONTINUATIONS]
    arbiter, relay = evidence[OVERLAPPING_PACKET_ARBITER], evidence[NATIVE_RELAY]
    parents = (BLOCKED_CLIENT_CONTINUATIONS, OVERLAPPING_PACKET_ARBITER, NATIVE_RELAY)
    build, cut, cases, scope = item['build'], item['common_cut'], item['continuations'], item['scope']
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['native_client_sha256'] != native['client_sha256'] or item['native_runner_sha256'] != native['runner_sha256']
            or item['strict_native_monitor_obligations_replayed'] != native['strict_monitor_obligations']
            or build['game_sha256'] != arbiter['game_sha256'] or build['arbiter_staged_sha256'] != arbiter['staged_sha256']
            or build['snow_game_sha256'] != relay['build']['staged_snow_game_sha256']
            or scope != {'workers_per_execution': 1, 'shared_contexts': 2, 'live_worker_processes_at_commit': 3,
                         'all_cuts_validated_before_any_suffix': True, 'public_fixed_test_inputs': True,
                         'deployment_schedule_law': None, 'production_probability': None}):
        raise ValueError('blocked Snow replay selects a different native client, worker, game or causal scope')
    if (cut['cut']['worker_quota'] != [1, 2, 2, 2, 2, 2, 2] or cut['cut']['client_received'] != [87, 88]
            or item['ports_in_count_order'][0] != 'InitiatorReceive' or cases['close']['client_receive_calls'] != []
            or any(len(cases[k]['client_receive_calls']) != 1 for k in ('complete', 'corrupt'))
            or cases['complete']['client_receive_calls'][0][2] != 'receipt'
            or cases['corrupt']['client_receive_calls'][0][2] != 'silent'):
        raise ValueError('blocked Snow replay changes a native cut or the charge for its continuation')
    return {'proof_sha256': RECEIPTS[BLOCKED_CLIENT_PACKET_REPLAY], 'common_cut_sha256': cut['worker_cut_sha256'],
            'initiator_receive_calls_after_cut': {'complete': 1, 'corrupt': 1, 'close': 0},
            'production_probability': None}


def selected_queued_native_access(evidence):
    item, arbiter = evidence[QUEUED_NATIVE_ACCESS], evidence[OVERLAPPING_PACKET_ARBITER]
    parents = (OVERLAPPING_PACKET_ARBITER, TWO_CLIENT_ACCESS_OBSERVATION, CLIENT_ACCESS_MONITOR, NATIVE_OVERLAP_PROJECTION)
    scope = item['scope']
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['native_client_sha256'] != evidence[CLIENT_ACCESS_MONITOR]['client_sha256']
            or item['certificate_sha256'] != evidence[CLIENT_ACCESS_MONITOR]['certificate_sha256']
            or item['game_sha256'] != arbiter['game_sha256'] or item['charged_ports'] != arbiter['charged_ports']
            or item['tools_sha256'] != arbiter['tools_sha256']
            or (scope['backend_workers'], scope['public_slots'], scope['cut_lengths']) != (1, 2, [24, 30, 36, 45])
            or scope['native_operand_or_result_identification_from_access_word'] is not False
            or any(scope[k] is not None for k in ('exact_native_internal_backend_order', 'full_game_law', 'production_probability'))
            or item['quiet_suffix_vectors']['new_game_calls'] != 0 or set(item['profiles']) != {'max', 'cortex-a53'}
            or any([r['checkpoints'][str(n)]['charged_application_returns'] for n in (24, 30, 36, 45)] != [0, 1, 2, 4]
                   for r in item['profiles'].values())
            or any(r['prefixes_checked_including_empty'] != 46 for r in item['profiles'].values())):
        raise ValueError('queued native access selects different charged operations, measured prefixes or scope')
    return {'proof_sha256': RECEIPTS[QUEUED_NATIVE_ACCESS], 'backend_workers': 1, 'prefixes_per_cpu': 46,
            'requires_causal_operands': True, 'production_probability': None}


def selected_streaming_fifo_scheduler(evidence):
    item = evidence[STREAMING_FIFO_SCHEDULER]
    parent = evidence[OVERLAPPING_PACKET_ARBITER]
    examples = item['host_vectors']
    if (item['parent_sha256'] != {OVERLAPPING_PACKET_ARBITER: RECEIPTS[OVERLAPPING_PACKET_ARBITER]}
            or item['tools_sha256'] != parent['tools_sha256'] or item['rustc'] != parent['rustc']
            or examples['source'] != parent['archive'] or examples['fifo_reply_lanes'] != [1, 0]
            or examples['archived_reply_lanes'] != [0, 1] or examples['matches_archived_delivery_order'] is not False
            or examples['runs'][-1] != {'pending': ['release2', 'deliver0', 'wait'], 'quota_stop': True,
                                        'wrong_handle_rejected': True}):
        raise ValueError('streaming FIFO scheduler selects a different worker, archive order or blocked-call behavior')
    return {'proof_sha256': RECEIPTS[STREAMING_FIFO_SCHEDULER], 'window_sizes': [1, 2],
            'archive_delivery_order_matched': False, 'decision_storage': 'three counters and a worker-active bit',
            'production_probability': None}


def selected_queued_authentication_verdict(evidence):
    item = evidence[QUEUED_AUTHENTICATION_VERDICT]
    parents = (QUEUED_NATIVE_ACCESS, BLOCKED_CLIENT_CONTINUATIONS, BLOCKED_CLIENT_PACKET_REPLAY, DUPLEX_TRAFFIC_KEYS)
    packet = evidence[BLOCKED_CLIENT_PACKET_REPLAY]
    queue = evidence[QUEUED_NATIVE_ACCESS]
    native = evidence[BLOCKED_CLIENT_CONTINUATIONS]
    scope = item['scope']
    live = item['live']
    runs = live['continuations']
    mid = {'complete': 'MID 42 1 1 - A 2 2', 'corrupt': 'MID 42 1 1 - A 2 2', 'close': 'MID 37 0 1 - A 1 2'}
    end = {'complete': 'END 43 1 1 A A 2 2', 'corrupt': 'END 43 1 1 R A 2 2', 'close': 'END 37 0 1 - A 1 2'}
    other = ['1', packet['common_cut']['transfers'][-2][2][8:], 'receipt', packet['common_cut']['peer_receipt_frame'][8:]]
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or (item['source_game_sha256'], item['charged_ports'], item['tools_sha256']) != (
                queue['game_sha256'], queue['charged_ports'], queue['tools_sha256'])
            or (item['native_client_sha256'], item['native_runner_sha256'], item['native_certificate_sha256']) != (
                native['client_sha256'], native['runner_sha256'], native['certificate_sha256'])
            or item['snow_game_sha256'] != packet['build']['snow_game_sha256']
            or scope['numerical_domain'] != ('same encrypted body and length as an earlier authentic reference; '
                                            'same response key, first nonce zero and empty AD')
            or scope['branch_markers'] != [11, 12] or scope['decrypt_return_marker'] != 8
            or scope['three_workers_committed_before_input'] is not True
            or any(scope[k] is not False for k in ('pre_open_eof_consumes_result', 'future_native_verdict_supplied_to_service',
                                                   'arbitrary_silent_implies_authentication_failure'))
            or any(scope[k] is not None for k in ('native_internal_schedule_law', 'production_probability'))
            or live['common_committed_before_any_continuation'] != 'CUT 36 0 1 - A 1 2'
            or live['all_intermediate_reports_before_final_verdict'] is not True
            or set(live['profiles']) != {'max', 'cortex-a53'} or set(runs) != set(end)
            or any(row['prefixes_checked'] != len(native['profiles']['max']['cut']['watched_word'])
                   + len(native['profiles']['max']['continuations'][case]['watched_suffix']) + 1
                   or row['before_verdict'] != mid[case] or row['complete'] != end[case]
                   or row['own_actual_open'] != packet['continuations'][case]['client_receive_calls']
                   or row['other_actual_open'] != other for case, row in runs.items())):
        raise ValueError('queued authentication verdict selects a different owner, open, branch or scope')
    return {'proof_sha256': RECEIPTS[QUEUED_AUTHENTICATION_VERDICT], 'common_messages_before_continuation': 36,
            'messages_before_authentication_branch': 42, 'requires_same_key_authenticated_reference': True,
            'production_probability': None}


def selected_ready_delivery_scheduler(evidence):
    item = evidence[READY_DELIVERY_SCHEDULER]
    fifo = evidence[STREAMING_FIFO_SCHEDULER]
    backend = evidence[OVERLAPPING_PACKET_ARBITER]
    vectors = item['host_vectors']
    scope = item['scope']
    archive = backend['archive']
    profiles = vectors['profiles']
    peers = evidence[PAIRED_PEERS]['schedules']
    seen = archive['public_span_events']
    releases = [lane for _, kind, lane in seen if kind == 'last_first_write']
    replies = [lane for _, kind, lane in seen if kind == 'read_second']
    if (item['parent_sha256'] != {STREAMING_FIFO_SCHEDULER: RECEIPTS[STREAMING_FIFO_SCHEDULER]}
            or fifo['parent_sha256'] != {OVERLAPPING_PACKET_ARBITER: RECEIPTS[OVERLAPPING_PACKET_ARBITER]}
            or backend['parents_sha256'][PAIRED_PEERS] != RECEIPTS[PAIRED_PEERS]
            or item['game_sha256'] != backend['game_sha256'] or item['charged_ports'] != backend['charged_ports']
            or item['tools_sha256'] != fifo['tools_sha256'] or item['rustc'] != fifo['rustc']
            or vectors['archive_public_span'] != archive or fifo['host_vectors']['source'] != archive
            or (releases, replies) != ([1, 0], [0, 1])
            or vectors['archived_release_lanes'] != releases or vectors['archived_reply_lanes'] != replies
            or vectors['policy_reply_lanes'] != replies or set(profiles) != {'max', 'cortex-a53'}
            or scope['domain'] != ('Two buffered original worker answers; FIFO service, public-owner priority '
                                   'inside each ready pair, forced sibling drain.')
            or scope['production_probability'] is not None or scope['native_hidden_service_order'] is not None):
        raise ValueError('ready delivery scheduler selects different service, delivery, archive or scope')
    for profile, row in profiles.items():
        honest = peers[profile]['honest']
        second = [r for r in honest['relay'] if r['phase'] == 'second' and 'read' in r]
        owners = [r['read'] for r in second]
        frames = [honest['peers'][owner]['frame_sha256']['second'] for owner in owners]
        if (owners != ['original', 'framed'] or row['wires'] != [r['frame'] for r in second]
                or row['release_lanes'] != releases or row['service_lanes_in_model'] != releases
                or row['reply_lanes'] != replies or row['reply_frame_sha256'] != frames):
            raise ValueError('ready delivery scheduler differs from owner-indexed archived replies')
    contrasts = vectors['contrasts']
    if (contrasts['blocked_reply_lanes'] != [1, 0] or contrasts['opposite_release_reply_lanes'] != [0, 1]
            or any(contrasts[k] is not True for k in ('original_causal_both_orders', 'late_higher_owner_waited',
                                                      'genuine_quota_stop'))):
        raise ValueError('ready delivery scheduler differs on pending worker, sibling drain or quota stop')
    return {'proof_sha256': RECEIPTS[READY_DELIVERY_SCHEDULER], 'model_service_lanes': releases,
            'archived_delivery_lanes': replies, 'blocked_delivery_lanes': contrasts['blocked_reply_lanes'],
            'native_hidden_service_order': None, 'production_probability': None}


def selected_partial_session_cancellation(evidence):
    item = evidence[PARTIAL_SESSION_CANCELLATION]
    backend = evidence[OVERLAPPING_PACKET_ARBITER]
    scope = item['scope']
    runtime = item['runtime']
    frame_bytes = set(backend['archive']['first_wire_bytes_per_service'])
    methods = {'Scheduler::interrupt_flight', 'Scheduler::isolated_step', 'Scheduler::isolation_over_schedule',
               'Scheduler::perform_observed_entered', 'Quota::tick', 'Worker::execute'}
    if (item['schema'] != 'partial-session-cancellation-v1'
            or item['parents_sha256'] != {OVERLAPPING_PACKET_ARBITER: RECEIPTS[OVERLAPPING_PACKET_ARBITER]}
            or item['game_sha256'] != backend['game_sha256']
            or item['tools_sha256'] != backend['tools_sha256'] or item['rustc'] != backend['rustc']
            or set(item['theorems']) != methods
            or scope['address'] != 'side and initiator attempt or responder context'
            or scope['cancellation'] != 'terminal stopped transfer on an incomplete inbound handshake frame'
            or scope['interrupted_transfer'] != 'retryable; pending read remains'
            or any(scope[k] is not True for k in ('arbitrary_finite_suffix', 'retains_prior_game_calls',
                                                  'quota_requires_served_operation'))
            or scope['physical_socket_or_process_cleanup'] is not None or scope['production_probability'] is not None):
        raise ValueError('partial session cancellation selects a different session, charge, worker or scope')
    first = runtime['server_first_prefixes']
    second = runtime['client_second_prefixes']
    if (frame_bytes != {52} or runtime['frame_bytes'] != 52 or first != 52 or second != 52
            or runtime['completed_frame_controls'] != 2 or runtime['new_stopped_owner_calls'] != 0
            or any(runtime[k] != first + second for k in ('premature_dispatches_without_call',
                                                          'foreign_responder_flights', 'foreign_initiator_finishes'))):
        raise ValueError('partial session cancellation differs on EOF cuts or future addressed and sibling calls')
    return {'proof_sha256': RECEIPTS[PARTIAL_SESSION_CANCELLATION], 'incomplete_fixture_cuts': first + second,
            'new_game_calls_of_stopped_owner': 0, 'requires_served_stop': True,
            'physical_socket_or_process_cleanup': None, 'production_probability': None}


def selected_snow_last_response_byte(evidence):
    item = evidence[SNOW_LAST_RESPONSE_BYTE]
    packet = evidence[BLOCKED_CLIENT_PACKET_REPLAY]
    prior = evidence[QUEUED_AUTHENTICATION_VERDICT]
    native = evidence[BLOCKED_CLIENT_CONTINUATIONS]
    observer = evidence[CLIENT_ACCESS_MONITOR]
    parents = (BLOCKED_CLIENT_PACKET_REPLAY, QUEUED_AUTHENTICATION_VERDICT, CLIENT_ACCESS_MONITOR, BLOCKED_CLIENT_CONTINUATIONS)
    common = packet['common_cut']
    profile = native['profiles']['max']
    word = item['common_watched_word']
    table = item['class_rows']
    codes = item['verdict_codes']
    scope = item['scope']
    def hashed(data):
        return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    if (item['schema'] != 1 or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['native_client_sha256'] != native['client_sha256']
            or item['source_game_sha256'] != packet['build']['game_sha256']
            or not item['snow_game_sha256'] == packet['build']['snow_game_sha256'] == prior['snow_game_sha256']
            or not item['monitor_certificate_sha256'] == native['certificate_sha256'] == observer['certificate_sha256']
            or item['common_cut_state'] != common['cut'] or item['common_worker_output_sha256'] != common['worker_cut_sha256']
            or word != profile['cut']['watched_word'] or len(word) != 36 or hashed(word) != item['common_watched_word_sha256']
            or item['common_marks'] != profile['emissions_through_cut'] or item['ports_in_count_order'] != packet['ports_in_count_order']
            or item['response_ciphertext_prefix_hex'] != common['transfers'][3][2][8:]
            or native['profiles']['max'] != native['profiles']['cortex-a53']):
        raise ValueError('last response byte changes the known cut, actual worker or observer')
    archive = profile['continuations']
    accepted = int(archive['complete']['peer_continuation'][1], 16)
    if (len(codes) != 257 or codes != ''.join('A' if b == accepted else 'R' for b in range(256)) + 'E'
            or set(table) != {'accept', 'reject', 'eof'}
            or item['anchor_last_bytes'] != {'complete': accepted, 'corrupt': int(archive['corrupt']['peer_continuation'][1], 16), 'close': None}
            or scope['actual_snow_workers'] != 257 or scope['shared_slots_per_worker'] != 2
            or scope['native_future_word_input'] is not False or scope['supplied_common_watched_prefix'] is not True
            or scope['only_post_cut_input'] != 'octet or EOF, then constant NEXT'
            or any(scope[k] is not None for k in ('native_timing', 'unsampled_sessions', 'production_probability'))):
        raise ValueError('last response byte changes the tested finite domain or gives the worker a future event')
    for name, verdict in [('complete','accept'),('corrupt','reject'),('close','eof')]:
        r = table[verdict]
        frame = archive[name]
        charged = int(name != 'close')
        if (r['verdict'] != verdict or r['watched_suffix'] != frame['watched_suffix']
                or r['marks'] != ([0] if not charged else [0,6,7,8,9,10,11 if name == 'complete' else 12])
                or r['response_opens'] != charged or r['initiator_receive_delta_by_slot'] != [charged,0]
                or r['backend_port_deltas_by_slot'] != [[charged,0,0,0,0,0,0],[0]*7]
                or r['receipt_bytes'] != frame['result']['receipt_bytes']
                or r['slot0_sent_after'] != frame['result']['guest_socket_sent'] or r['slot0_received_after'] != frame['result']['guest_socket_received']
                or (r['slot1_sent_after'],r['slot1_received_after']) != (118,88)):
            raise ValueError('last response byte changes the charge, generated verdict, or observed bytes')
        receipt = bytes.fromhex(r['receipt_wire_hex'])
        expected = packet['continuations'][name]['client_receive_calls']
        wanted = b'' if name != 'complete' else bytes.fromhex('00000020' + expected[0][3])
        if (receipt != wanted or len(receipt) != r['receipt_bytes']
                or r['receipt_wire_sha256'] != (hashlib.sha256(receipt).hexdigest() if receipt else None)):
            raise ValueError('last response byte changes the generated receipt frame')
    source = item['response_ciphertext_prefix_hex']
    rows = [dict(table[{'A':'accept','R':'reject','E':'eof'}[code]], last_byte=None if i==256 else i,
                 receive_operand_hex=None if i==256 else source+format(i,'02x')) for i,code in enumerate(codes)]
    if hashed(rows) != item['expanded_rows_sha256']:
        raise ValueError('last response byte changes the expanded per-choice observations')
    return {'proof_sha256': RECEIPTS[SNOW_LAST_RESPONSE_BYTE], 'common_prefix_events': len(word),
            'final_octets': 256, 'accepted_octets': codes.count('A'), 'rejected_octets': codes.count('R'),
            'eof_initiator_opens': table['eof']['response_opens'], 'receipt_bytes_on_accept': table['accept']['receipt_bytes'],
            'native_future_word_input': False, 'production_probability': None}


def selected_ready_policy_cost(evidence):
    result = evidence[READY_POLICY_COST]
    parent = evidence[READY_DELIVERY_SCHEDULER]
    vectors, scope = result['host_vectors'], result['scope']
    expected_bounds = {'admission_scans': 'R*(R-1)/2 + refused_scans', 'refused_scans_upper': 'F*R', 'decision_owner_reads_upper': 'D + owed', 'polls': 'I + D + W', 'row_appends': 'R', 'mark_appends': 'R + I + S + D', 'prior_slots_per_vector': 'N*(N-1)/2'}
    if (result['parent_sha256'] != {READY_DELIVERY_SCHEDULER: RECEIPTS[READY_DELIVERY_SCHEDULER]}
            or result['tools_sha256'] != parent['tools_sha256'] or result['rustc'] != parent['rustc']
            or result['game_sha256'] != parent['game_sha256'] or result['charged_ports'] != parent['charged_ports']
            or result['strict_including_dependencies'] != 384 or result['bounds'] != expected_bounds
            or vectors['archive_public_span'] != parent['host_vectors']['archive_public_span']
            or set(result['semantic_controls']) != {'omit_admission_probe', 'miss_second_owner_probe',
                'bill_new_element_as_moved', 'discard_partial_pair_credit', 'ignore_refused_scan_mass'}
            or scope['allocator_copy_bytes'] is not None or scope['worker_time'] is not None
            or scope['production_probability'] is not None
            or scope['relocation_premise'] != "Each append relocates at most its vector's previous length of existing elements once."):
        raise ValueError('ready policy cost selects different source, cost bounds, or allocator and deployment scope')
    runs = vectors['runs']
    if len(runs) != 3:
        raise ValueError('ready policy cost differs on measured finite cases')
    pair, blocked, backlog = runs
    if (pair['case'] != 'archived_pair' or pair['scan_rows'] != [0, 1, 2, 2]
            or pair['choice_owner_reads'] != [0, 0, 2, 0, 0, 0] or pair['waits'] != 14
            or (pair['rows'], pair['marks']) != (3, 12)
            or pair['prior_slots'] != [n * (n-1) // 2 for n in (pair['rows'], pair['marks'])]
            or blocked != {'case':'blocked', 'inflight_at_cut':1, 'waits_at_cut':37,
                           'choice_owner_reads_at_cut':0, 'retained_at_cut':[2, 6], 'latest_refused_scan':2}
            or backlog['case'] != 'unserved_backlog' or (backlog['accepted'], backlog['refused']) != (32, 17)
            or (backlog['rows'], backlog['marks']) != (32, 32)
            or backlog['accepted_scans'] != backlog['accepted'] * (backlog['accepted']-1) // 2
            or backlog['refused_scans'] != backlog['refused'] * backlog['rows']):
        raise ValueError('ready policy cost differs from repeated admission, finite blocked or ready-pair observations')
    return {'proof_sha256': RECEIPTS[READY_POLICY_COST], 'source_sha256': RECEIPTS[READY_DELIVERY_SCHEDULER],
            'prefix_bounds': result['bounds'], 'allocator_copy_bytes': None, 'worker_time': None,
            'production_probability': None}


def selected_native_partial_handshake_stop(client,evidence):
    item = evidence[NATIVE_PARTIAL_HANDSHAKE_STOP]
    native, scheduler = evidence[SECOND_FLIGHT_INGRESS], evidence[PARTIAL_SESSION_CANCELLATION]
    symbolic, scope, profiles = item['symbolic'], item['scope'], item['cuts']['profiles']
    if (item['schema'] != 'native-partial-handshake-stop-v1' or item['client_sha256'] != client
            or item['client_sha256'] != native['client_elf_sha256']
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in (SECOND_FLIGHT_INGRESS,PARTIAL_SESSION_CANCELLATION)}
            or item['game_sha256'] != scheduler['game_sha256'] or item['tools_sha256'] != scheduler['tools_sha256']
            or item['rustc'] != scheduler['rustc'] or item['native_tools_sha256'] != native['tools_sha256']
            or scope['second_read_entry'] != native['reader_handoff']['start']
            or scope['selected_noise_reader'] != native['reader_handoff']['reader']
            or scope['role'] != 'initiator' or scope['phase'] != 'second Noise flight'
            or scope['client_entry'] != '0x382a44' or scope['arbitrary_proper_offsets'] != 52
            or scope['terminal_owner_future_calls'] != 0
            or any(scope[k] is not True for k in ('post_approval_fixture','prior_first_call_preserved',
                     'other_contexts_may_advance','faithful_addressed_socket_outcomes_required','ordinary_nonreentrant_cleanup_required'))
            or any(scope[k] is not None for k in ('physical_service_stop','production_schedule_law','production_probability'))):
        raise ValueError('native partial handshake stop differs on client, source, scope or required platform conditions')
    if (set(profiles) != {'max','cortex-a53'} or item['strict_verus'] != 318
            or set(symbolic['protocol_to_main_error']) != {'0/0','0/1','1/0','1/1'}
            or symbolic['main_cleanup']['request_site'] != '0x38aa98'
            or symbolic['main_cleanup']['release_site'] != '0x38aaf0'
            or symbolic['main_cleanup']['reachable_instructions'] != 59
            or symbolic['main_cleanup']['reachable_request_or_release'] is not False
            or any(record!=native['native_cases'][key] for key,record in symbolic['socket_cases'].items())
            or set(symbolic['socket_cases']) != {k for k in native['native_cases'] if k.split('/')[2] in ('progress','eintr','zero')}
            or symbolic['ingress_returns'] != {k:native['transitions'][k] for k in
                                               ('initialize','admitted','io_error/00','io_error/01','io_error/10','io_error/11')}):
        raise ValueError('native partial handshake stop selects a different native cursor or process return')
    for row in profiles.values():
        if (row['proper_offsets'] != list(range(52))
                or row['eof_demand_bytes'] != [4-k if k<4 else 52-k for k in range(52)]
                or row['eof_private_result'] != [3,2] or row['after_EOF_addressed_calls'] != 0
                or row['positive_full_frame'] != 'COMPLETE 52 0 1 1'):
            raise ValueError('native partial handshake stop differs on original socket, full control or future calls')
    return {'proof_sha256':RECEIPTS[NATIVE_PARTIAL_HANDSHAKE_STOP], 'client_elf_sha256':client,
            'proper_offsets_per_cpu':52, 'post_approval_socket_fixture':True, 'new_stopped_owner_calls':0,
            'physical_service_stop':None, 'production_probability':None}


def selected_native_last_response_byte(evidence):
    item = evidence[NATIVE_LAST_RESPONSE_BYTE]
    blocked = evidence[BLOCKED_CLIENT_CONTINUATIONS]
    packet = evidence[BLOCKED_CLIENT_PACKET_REPLAY]
    scope = item['scope']
    def sha(value):
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    parents = (BLOCKED_CLIENT_CONTINUATIONS, BLOCKED_CLIENT_PACKET_REPLAY, QUEUED_AUTHENTICATION_VERDICT,
               CLIENT_ACCESS_MONITOR, CLIENT_RESPONSE_OPEN, CLIENT_APPLICATION_VERDICT)
    if (item['schema'] != 'native_last_response_byte_v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['client_sha256'] != blocked['client_sha256']
            or item['archived_paired_runner_sha256'] != blocked['runner_sha256']
            or item['monitor_certificate_sha256'] != blocked['certificate_sha256']
            or item['native_tools_sha256'] != blocked['native_tools_sha256']
            or item['strict_monitor_obligations'] != blocked['strict_monitor_obligations']
            or item['hol_statement_sha256'] != evidence[CLIENT_RESPONSE_OPEN]['hol_statement_sha256']
            or scope['fresh_finish_inputs_per_cpu'] != 256 or scope['fresh_socket_runs'] != 0
            or scope['prior_paired_runs_per_cpu'] != 3 or scope['prior_eof_per_cpu'] != 1
            or scope['private_memory_observed'] is not False or scope['production_probability'] is not None
            or scope['runner_entry'] != '0x385714' or scope['runner_symbol'] != 'Awaiting::finish'
            or item['nonce'] != 0 or item['associated_data_bytes'] != 0):
        raise ValueError('native last response byte uses a different client, proof, transport or observation scope')
    paths = item['native_caller_paths']
    if any(paths[k] != evidence[CLIENT_RESPONSE_OPEN]['trace']['public/'+k] for k in ('tag_match','tag_difference')) or any(
            paths[k] != evidence[CLIENT_APPLICATION_VERDICT]['native_decisions'][k] for k in ('complete','tag_reject')):
        raise ValueError('native last response byte uses different tag or outer caller paths')
    prefix = item['response_ciphertext_prefix_hex']
    transfers = packet['common_cut']['transfers']
    if (len(prefix) != 62 or transfers[3] != [0,'to client','00000020'+prefix]
            or item['common_transfers_sha256'] != sha(transfers)
            or set(item['profiles']) != {'max', 'cortex-a53'}):
        raise ValueError('native last response byte differs from the paired public wire prefix')
    digest_by_cpu = {}
    for cpu, profile in item['profiles'].items():
        reference = blocked['profiles'][cpu]
        word = reference['cut']['watched_word']
        if item['common_watched_word'] != word or item['common_watched_word_sha256'] != sha(word):
            raise ValueError('native last response byte differs from the selected public two-client schedule')
        cases = reference['continuations']
        good = cases['complete']['peer_continuation'][1]
        accepted = int(good, 16)
        if (accepted != item['accepted_last_byte'] or profile['finish_executions'] != 256
                or profile['verdict_codes'] != 'R'*accepted+'A'+'R'*(255-accepted)+'E'):
            raise ValueError('native last response byte selects an incomplete or different finite domain')
        receipt = packet['continuations']['complete']['receipt_frame']
        if receipt != '00000020'+hashlib.sha256(bytes.fromhex(prefix+good)).hexdigest():
            raise ValueError('native last response byte selects a different receipt')
        for name, old, mark in [('accept','complete',11),('reject','corrupt',12),('eof','close',0)]:
            row, ref = profile['class_rows'][name], cases[old]
            wire = receipt if name == 'accept' else ''
            if (row['verdict'] != name or row['watched_suffix'] != ref['watched_suffix']
                    or row['marks'] != ([0,6,7,8,9,10,mark] if mark else [0])
                    or row['response_opens'] != int(bool(mark)) or row['receipt_wire_hex'] != wire
                    or row['receipt_bytes'] != ref['result']['receipt_bytes']
                    or row['receipt_wire_sha256'] != (ref['result']['receipt_sha256'] if wire else None)
                    or row['slot0_sent_after'] != ref['result']['guest_socket_sent']
                    or row['slot0_received_after'] != ref['result']['guest_socket_received']):
                raise ValueError('native last response byte selects a different public suffix, charge or receipt')
        expanded, pcs = [], []
        for index, code in enumerate(profile['verdict_codes']):
            row = profile['class_rows'][{'A':'accept','R':'reject','E':'eof'}[code]]
            expanded.append({**row, 'last_byte': index if index<256 else None,
                             'receive_operand_hex': prefix+f'{index:02x}' if index<256 else None})
            if index<256:
                pcs.append([pair[1] for pair in row['watched_suffix'][1:]])
        if sha(expanded) != profile['expanded_rows_sha256'] or sha(pcs) != profile['measured_pc_sequences_sha256']:
            raise ValueError('native last response byte differs on expanded rows or measured instructions')
        digest_by_cpu[cpu] = profile['expanded_rows_sha256']
    return {'proof_sha256': RECEIPTS[NATIVE_LAST_RESPONSE_BYTE], 'accepted_last_byte': item['accepted_last_byte'],
            'native_finish_executions_per_cpu': 256, 'native_cpus': sorted(digest_by_cpu),
            'expanded_rows_sha256': digest_by_cpu, 'measured_full_tag_cases': 512, 'fresh_socket_runs': 0,
            'prior_paired_runs_per_cpu': 3, 'eof_response_opens': 0,
            'receipt_provenance': item['provenance']['receipt_wire_hex'], 'production_probability': None}


def selected_final_byte_choice_coupling(evidence):
    item = evidence[FINAL_BYTE_CHOICE_COUPLING]
    parents = (NATIVE_LAST_RESPONSE_BYTE, SNOW_LAST_RESPONSE_BYTE, QUEUED_AUTHENTICATION_VERDICT,
               STOPPED_PUBLIC_OBSERVER, BLOCKED_CLIENT_CONTINUATIONS)
    snow = evidence[SNOW_LAST_RESPONSE_BYTE]
    previous = evidence[QUEUED_AUTHENTICATION_VERDICT]
    scope = item['scope']
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['selected_client_sha256'] != previous['native_client_sha256']
            or item['supplied_prefix_sha256'] != snow['common_watched_word_sha256']
            or item['tools_sha256'] != previous['tools_sha256'] or set(item['profiles']) != {'max', 'cortex-a53'}
            or any(r['compared_rows'] != 257 or r['comparison_input_sha256'] != item['snow_comparison_input_sha256']
                   for r in item['profiles'].values()) or (scope['byte_choices'], scope['eof_choices'], scope['authentic_octet']) != (256, 1, 84)
            or any(scope[k] is not True for k in ('prefix_supplied', 'strategy_uses_common_prefix_and_seed',
                                                  'receipt_published_only_at_terminal_observation'))
            or (scope['native_finish_inputs_per_cpu'], scope['new_native_socket_runs']) != (256, 0)
            or scope['socket_summary_uses_caller_contract_and_archives'] is not True or scope['hold_extends_word'] is not False or scope['stopped_projected_acceptance_mass_difference'] != 0
            or scope['wall_clock_or_interleaved_socket_law'] is not None or scope['production_probability'] is not None):
        raise ValueError('final-byte choice coupling selects a different domain, observed experiment or deployment scope')
    return {'proof_sha256': RECEIPTS[FINAL_BYTE_CHOICE_COUPLING], 'final_byte_or_eof_choices': 257,
            'accepting_octet': scope['authentic_octet'], 'stopped_fixture_acceptance_mass_difference': 0,
            'prefix_supplied': True, 'native_finish_inputs_per_cpu': 256, 'new_native_socket_runs': 0,
            'production_probability': None}


def selected_application_prefix_coupling(evidence):
    item = evidence[APPLICATION_PREFIX_COUPLING]
    joint = evidence[JOINT_BUDGET]
    ready = evidence[READY_DELIVERY_SCHEDULER]
    vectors = item['fixture']
    scope = item['scope']
    induction = item['parent_induction']
    parents = (JOINT_BUDGET, STOPPED_PUBLIC_OBSERVER, READY_DELIVERY_SCHEDULER)
    costs = ['left prefix residual', 'joint left', 'one middle epsilon', 'joint right', 'right prefix residual']
    if (item['schema'] != 'application-prefix-coupling-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['scheduler_game_sha256'] != ready['game_sha256']
            or item['tools_sha256'] != joint['tools_sha256']
            or induction['proof_only'] != 'header_deadline::profile_mass'
            or induction['original_sha256'] != joint['staged_experiment_sha256']['proof/noise-packets/header_deadline_profile.rs']
            or induction['statement_and_all_other_source_preserved'] is not True
            or induction['strengthened_sha256'] != item['staged_entries_sha256']['explicit_parent_induction']
            or item['strict_addressed_prerequisites'] != joint['strict_addressed_prerequisites']
            or item['theorem'] != 'prefix_application::application' or scope['costs'] != costs
            or scope['application_observer'] != 'host_stream and one common stopped-cut predicate'
            or scope['active_laws_generated_by'] != "run on each arm's own finite trial law"
            or scope['seed'] != 'one fixed public seed'
            or scope['typed_queue_observer'] != ['queue_stop::release', 'queue_stop::turn']
            or scope['hidden_service_adds_surface_item'] is not False or scope['native_timing_hidden'] is not None
            or scope['same_environment_and_host_on_positive_tickets'] is not True
            or scope['conditional_next_marginals_per_arm'] is not True
            or scope['middle_epsilon_instantiated_from_scheduler_game'] is not False
            or scope['archive_weights_measured'] is not False
            or scope['deployed_kernel_law'] is not None or scope['production_probability'] is not None):
        raise ValueError('application prefix coupling selects a different theorem, observer, game or law')
    seen = ready['host_vectors']
    if (vectors['release_lanes'] != seen['archived_release_lanes']
            or vectors['ready_reply_lanes'] != seen['policy_reply_lanes']
            or vectors['blocked_reply_lanes'] != seen['contrasts']['blocked_reply_lanes']
            or set(vectors['profiles']) != set(seen['profiles'])
            or (vectors['illustrative_weight'], vectors['votes'], vectors['charges'], vectors['actual_gap'])
            != (24, [13, 11, 8, 6], [2, 3, 2], 7)
            or vectors['exhaustion_is_terminal'] is not False or vectors['post_stop_suffixes_may_differ'] is not True
            or (vectors['survivors_at_unequal_prefix'], vectors['eligible_child_survivors']) != (4, 2)):
        raise ValueError('application prefix coupling differs on public prefixes, conditional capacity or weighted example')
    return {'proof_sha256': RECEIPTS[APPLICATION_PREFIX_COUPLING], 'theorem': item['theorem'],
            'requires_two_conditional_prefix_certificates': True, 'charges_one_middle_epsilon': True,
            'fixed_public_seed': True, 'illustrative_gap': [vectors['actual_gap'], vectors['illustrative_weight']],
            'deployed_kernel_law': None, 'production_probability': None}


def selected_final_byte_prefix_credit(evidence):
    item = evidence[FINAL_BYTE_PREFIX_CREDIT]
    choice = evidence[FINAL_BYTE_CHOICE_COUPLING]
    app = evidence[APPLICATION_PREFIX_COUPLING]
    scope = item['scope']
    staged = item['staged_sources_sha256']
    p = 'proof/application-prefix-coupling/'
    expected_native = {c: row['comparison_input_sha256'] for c, row in choice['profiles'].items()}
    if (item['schema'] != 'final-byte-prefix-credit-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in (FINAL_BYTE_CHOICE_COUPLING, APPLICATION_PREFIX_COUPLING)}
            or item['selected_client_sha256'] != choice['selected_client_sha256']
            or not item['tools_sha256'] == choice['tools_sha256'] == app['tools_sha256']
            or item['comparison_arms_sha256'] != {'snow': choice['snow_comparison_input_sha256'], 'native':expected_native}
            or staged['proof/ideal-attestation/application_prefix.rs'] != app['inputs_sha256'][p+'coupling.rs']
            or staged['proof/ideal-attestation/prefix_budget.rs'] != app['inputs_sha256'][p+'budget.rs']
            or staged['proof/ideal-attestation/fixture.rs'] != choice['inputs_sha256']['proof/final-byte-choice-coupling/coupling.rs']
            or app['theorem'] != 'prefix_application::application' or item['theorem'] != 'final_byte_credit::root_certificate'
            or (scope['certificate'],scope['residual'],scope['fixed_seed_prefix_residual'])
                != ('prefix_application::cert','prefix_application::lost',0)
            or scope['represented_host_inputs'] != ['shared public seed','supplied 36-event prefix']
            or scope['seed_law'] != 'arbitrary finite common nonnegative integer weights'
            or scope['stopping_rule'] != 'any predicate of the shared seed and seen prefix'
            or scope['terminal_visible_only_at_completion'] is not True or scope['hold_requires_exhaustion_edge'] is not True
            or scope['deterministic_attachment_all_integral_submasses'] is not True
            or scope['full_credit_for_arbitrary_mixed_attachment'] is not False
            or scope['deployment_trial_marginals_established'] is not False or scope['production_probability'] is not None):
        raise ValueError('final-byte prefix credit differs on the parent articles, public seed, or population')
    counts = item['profiles']
    if (set(counts) != {'cortex-a53','max'} or any(row != {
            'decision_paths':258,'public_stop_depth_checks':12111,'never_stop_terminal':257,
            'never_stop_active_exhaustion':1,'illustrative_three_tickets_per_seed_total':774,
            'hold_without_exhaustion_level_credit':0,'mixed_half_half_credit_at_mass_1_and_2':[0,2]
            } for row in counts.values())):
        raise ValueError('final-byte prefix credit differs on a stopped fixture or integer quota')
    return {'proof_sha256':RECEIPTS[FINAL_BYTE_PREFIX_CREDIT], 'fixed_seed_prefix_residual':0,
            'decision_paths':258,'stop_positions_tested_per_profile':12111,
            'deployment_trial_marginals_established':False, 'production_probability':None}


def selected_paired_socket_prefix_projection(evidence):
    item=evidence[PAIRED_SOCKET_PREFIX_PROJECTION]
    blocked=evidence[BLOCKED_CLIENT_CONTINUATIONS]
    paired=evidence[TWO_CLIENT_ACCESS_OBSERVATION]
    stop=evidence[STOPPED_PUBLIC_OBSERVER]
    scope=item['scope']
    if (item['schema']!='paired-socket-prefix-projection-v1'
            or item['parents_sha256']!={p:RECEIPTS[p] for p in (BLOCKED_CLIENT_CONTINUATIONS,TWO_CLIENT_ACCESS_OBSERVATION,STOPPED_PUBLIC_OBSERVER)}
            or not item['native_client_sha256']==blocked['client_sha256']==paired['client_sha256']
            or not item['runner_sha256']==blocked['runner_sha256']==paired['runner_sha256']
            or item['native_tools_sha256']!=blocked['native_tools_sha256'] or item['tools_sha256']!=stop['tools_sha256']
            or (scope['fresh_native_pairs'],scope['controlled_guests_per_pair'],scope['shared_socket_prefix_events'],
                scope['sibling_ready_before_read'],scope['sibling_fionread_after_four_receipt_bytes'],
                scope['earlier_lane_pending_guest_recv_bytes'])!=(6,2,16,36,32,1)
            or any(scope[k] is not True for k in ('policy_only_observes_completed_sibling_receipt_prefix',
                                                 'explicit_second_peer_eof_is_pair_terminal','ordinary_peer_io_only'))
            or scope['per_lane_eof_is_pair_terminal'] is not False or scope['published_private_guest_result'] is not False
            or any(scope[k] is not None for k in ('native_internal_service_order','chronological_instruction_or_timing_law','production_probability'))):
        raise ValueError('paired socket prefix projection differs on its client, actual observer, or qualified scope')
    cases={'after_header':(88,16,[54,87],[55,88],[36,36]),'after_receipt':(88,48,[86,48],[87,88],[36,36]),
           'eof_after_header':(52,16,[None,51],[19,52],[0,36])}
    traces=item['traces']
    if (set(item['profiles'])!={'max','cortex-a53'} or item['profiles']['max']!=item['profiles']['cortex-a53']
            or set(item['profiles']['max'])!=set(cases) or len(traces)!=3):
        raise ValueError('paired socket prefix projection differs on CPU or case coverage')
    common=[]
    for label,expected in cases.items():
        row=item['profiles']['max'][label]
        raw=traces[row['trace_sha256']]
        actual=(row['events'],row['earlier_lane_action_after_events'],row['observed_receipt_completed_at'],
                row['peer_eof_observed_at'],row['receipt_octets_at_pair_eof'])
        if (actual!=expected or row['tested_stops']!=len(raw)+1 or len(raw)!=row['events']
                or row['trace_sha256']!=hashlib.sha256(json.dumps(raw,sort_keys=True,separators=(',',':')).encode()).hexdigest()
                or raw[9]!=[1,'available','',36] or raw[14]!=[1,'available','',32] or raw[15]!=[0,'available','',0]):
            raise ValueError('paired socket prefix projection differs on buffered bytes, receipt order, or EOF')
        common.append(raw[:16])
    if not common[0]==common[1]==common[2]:
        raise ValueError('paired socket prefix projection differs before the common choice')
    return {'proof_sha256':RECEIPTS[PAIRED_SOCKET_PREFIX_PROJECTION], 'fresh_native_pairs':6, 'shared_socket_prefix_events':16,
            'sibling_ready_before_read':36, 'sibling_fionread_after_four_receipt_bytes':32,
            'paired_terminal':'second observed peer EOF','production_probability':None}


def selected_branching_prefix_reservation(evidence):
    item = evidence[BRANCHING_PREFIX_RESERVATION]
    final = evidence[FINAL_BYTE_PREFIX_CREDIT]
    app = evidence[APPLICATION_PREFIX_COUPLING]
    scope = item['scope']
    parents = (FINAL_BYTE_PREFIX_CREDIT, APPLICATION_PREFIX_COUPLING)
    if (item['schema'] != 'branching-prefix-reservation-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['selected_client_sha256'] != final['selected_client_sha256']
            or item['comparison_arms_sha256'] != final['comparison_arms_sha256']
            or not item['tools_sha256'] == final['tools_sha256'] == app['tools_sha256']
            or item['strict_addressed_prerequisites'] != app['strict_addressed_prerequisites']
            or item['theorem'] != 'branching_application::complete'
            or (scope['prefix_certificate'], scope['prefix_residual']) != ('prefix_application::cert', 'prefix_application::lost')
            or scope['whole_subtree_refinement'] != 'F*m=b*L'
            or scope['always_sufficient_positive_factor'] != 'L'
            or (scope['full_root_factor'], scope['matched_root_stopped_cost']) != (1, 0)
            or scope['requires_matching_next_laws_on_live_prefixes'] is not True
            or scope['arbitrary_unequal_kernel_zero_cost'] is not False
            or scope['rounding_shortfall_numerator_per_listed_edge_at_most'] != 'L*R-1'
            or scope['application_cost'] != ['left header/callback', 'one middle epsilon', 'right header/callback']
            or scope['fixed_public_seed'] is not True or scope['measured_deployment_weights'] is not False
            or scope['production_probability'] is not None):
        raise ValueError('branching prefix reservation differs on the population, refinement units or application costs')
    profiles = item['profiles']
    if set(profiles) != {'max', 'cortex-a53'} or set(profiles) != set(final['profiles']):
        raise ValueError('branching prefix reservation requires both archived CPU profiles')
    for cpu, result in profiles.items():
        if (result['prior_events'] != 36 or result['attachment_masses'] != [6, 12]
                or (result['original_denominator'], result['refinement'], result['refined_denominator']) != (12, 6, 72)
                or (result['incoming'],result['refined_incoming'],result['refined_authentic_accepts']) != (1, 6, 1)
                or (result['conditional_authentic_probability'],result['whole_experiment_authentic_share']) != ('1/6','1/72')
                or result['half_half_unscaled_capacities'] != final['profiles'][cpu]['mixed_half_half_credit_at_mass_1_and_2']
                or result['mixed_nodes'] != 3 or result['never_stop_rule_terminal_exhausted'] != [0,4,2]
                or result['early_stop_rule_terminal_exhausted'] != [3,1,2]
                or (result['equalized_root_weight'],result['equalized_root_unscaled_credit']) != (12,12)
                or result['unequal_numerator_costs_over_nine'] != [6,12,18]):
            raise ValueError('branching prefix reservation differs on a stopped population or its denominator')
    return {'proof_sha256': RECEIPTS[BRANCHING_PREFIX_RESERVATION], 'theorem': item['theorem'],
            'mixed_nodes_in_fixture': 3, 'refined_attachment_mass': [6,72],
            'matched_root_stopped_cost': 0, 'requires_matching_reached_next_laws': True,
            'measured_deployment_weights': False, 'production_probability': None}


def selected_paired_receipt_policy_law(evidence):
    item=evidence[PAIRED_RECEIPT_POLICY_LAW]
    peer=evidence[PAIRED_SOCKET_PREFIX_PROJECTION]
    parent=evidence[BRANCHING_PREFIX_RESERVATION]
    scope=item['scope']
    example=item['lab_example']
    keys=['after_header','after_receipt','eof_after_header']
    if (item['schema']!='paired-receipt-policy-law-v1' or item['parents_sha256']!={
                p:RECEIPTS[p] for p in (PAIRED_SOCKET_PREFIX_PROJECTION,BRANCHING_PREFIX_RESERVATION)}
            or item['native_client_sha256']!=peer['native_client_sha256'] or item['runner_sha256']!=peer['runner_sha256']
            or not item['tools_sha256']==parent['tools_sha256']==peer['tools_sha256']
            or item['measured_streams_sha256']!={cpu:{k:g[k]['trace_sha256'] for k in keys} for cpu,g in peer['profiles'].items()}
            or parent['theorem']!='branching_application::complete'
            or (scope['common_socket_operations'],scope['first_distinct_operation'])!=(16,17)
            or scope['common_socket_operations']!=peer['scope']['shared_socket_prefix_events']
            or scope['observer']!='recorded peer tuple and paired EOF'
            or scope['verdict']!='zero if stopped on common prefix, otherwise exact total variation of declared policy weights'
            or scope['weights']!='declared finite lab replay, independent of observed CPU sample frequencies'
            or scope['new_native_acquisitions']!=0 or scope['production_probability'] is not None
            or any(scope[k] is not True for k in ('complete_shared_weight_certificate','matched_overlap_separate_subpopulation',
                                                 'policies_selected_before_trial_but_hidden_from_socket_observer','same_stop_seed_and_predicate'))):
        raise ValueError('paired receipt policy law differs on the measured streams, theorem, or observer')
    if (example['order']!=keys or example['left_tickets']!=[5,3,2] or example['right_tickets']!=[2,8,10]
            or example['cross_products']!=[80,-20,-60] or example['common_subpopulation_tickets']!=[20,60,40]
            or (example['common_prefix_gap_numerator'],example['live_numerator'],example['full_denominator'])!=(0,80,200)
            or example['live_gap_reduced']!=[2,5] or example['stop_limits_checked']!=90
            or example['adaptive_rule_numerators']!={'count32':0,'peer_eof':80}
            or example['premature_announcement_at_first_event']!=[0,80]
            or example['proportional_weights_unstopped_numerator']!=0):
        raise ValueError('paired receipt policy law differs on the declared ticket or cutoff examples')
    return {'proof_sha256':RECEIPTS[PAIRED_RECEIPT_POLICY_LAW], 'common_socket_operations':16,
            'first_distinct_operation':17, 'lab_gap_through_common_prefix':[0,1],
            'lab_gap_after_first_distinct_operation':[2,5],'production_probability':None}


def selected_approval_game_marginals(evidence):
    item = evidence[APPROVAL_GAME_MARGINALS]
    prior = evidence[APPROVAL_STATEMENT_REUSE]
    slots = evidence[APPROVAL_SIGNING_SLOTS]
    parents = {p: RECEIPTS[p] for p in (APPROVAL_STATEMENT_REUSE, APPROVAL_SIGNING_SLOTS)}
    scope = {'capacity': 'Nleaf*Nissue+S with indexed chronological signing ordinals',
     'comparison': 'comparison::public_approval_floor',
     'cost': 'one whole-run CryptoVerif loss on its separate game population',
     'deployment_advantage': None,
     'game_population': 'complete signing-game traces with indexed leaf histories and their own '
                        'weights',
     'ideal_population': 'completed original Trial histories, optional source-probe capture',
     'matrix': 'allocation::charge_once',
     'observer': 'threshold of distinct approved nonces on the adversary-owned pre-submit client',
     'physical_marginals_measured': False,
     'real_floor': 'comparison::report_mass and comparison::mean_to_tail',
     'real_population': 'completed original Trial histories with bounded attempts; raw '
                        'successful-call mass minus repeated-success mass',
     'source': 'watch::Watch::attempt -> probe::Probe::observe -> setup::test_offer -> '
               'client::approve',
     'ticket_unit': 'one unit of 1/(ideal_total * whole_game_total)',
     'unpaid': 'unassigned passing ideal mass plus assigned passing cells in the union of trace, '
               'capacity and reached backend exceptions',
     'v1_grants_online_issuer': False,
     'whole_game': 'comparison::ideal_charge'}
    arithmetic = {'hypothetical': {'advantage_floor': '4/15',
                      'approval_occurrence_mass': 13,
                      'ideal_threshold_rate': '1/3',
                      'mean_distinct': '11/5',
                      'real_threshold_floor': '3/5',
                      'real_threshold_rate': '3/5',
                      'repeat_mass': 2,
                      'single_game_loss': '1/5',
                      'totals': [5, 6, 10],
                      'unpaid_rate': '2/15',
                      'unpaid_units': 8},
     'observed_deployment_approvals': 0,
     'overspend_rejections': ['ideal row', 'whole game column'],
     'small_integer_allocations': 1336}
    controls = {'accept_unrelated_game_prefix': 'comparison::matched_hit',
     'credit_wrong_replication_slot': 'comparison::matched_hit',
     'discard_repeat_charge': 'comparison::distinct_report',
     'forget_unmatched_selected_mass': 'allocation::decompose',
     'invert_actual_approval_threshold': 'watch::attempt',
     'omit_hash_backend_disagreement': 'comparison::matched_hit',
     'spend_game_tickets_twice': 'allocation::charge_once',
     'use_ideal_weight_for_game_loss': 'comparison::normalize'}
    if (item['schema'] != 'approval-game-marginals/v1' or item['parents_sha256'] != parents
            or slots['parent_sha256'] != parents[APPROVAL_STATEMENT_REUSE]
            or item['full_predecessor_join'] != slots['strict_join_with_resources']
            or item['strict_join'] != slots['strict_join_with_resources'] + 48
            or item['scope'] != scope or item['calculations'] != arithmetic
            or item['semantic_controls'] != controls
            or item['inputs_sha256']['assurance/security-experiment.md'] != '33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9'
            or item['joint_loss_expression'] != prior['cryptoverif']['bound']
            or any(item[k] != prior[k] for k in ('production_boundary_tree_sha256','tools_sha256','rustc_sha256'))):
        raise ValueError('approval game marginals changed its experiment, separate populations or signing game')
    return {'proof_sha256': RECEIPTS[APPROVAL_GAME_MARGINALS], 'parents_sha256': parents,
            'scope': scope, 'calculations': arithmetic, 'joint_loss_expression': item['joint_loss_expression']}


def selected_approval_statement_reuse(evidence):
    item = evidence[APPROVAL_STATEMENT_REUSE]
    slots = evidence[APPROVAL_SIGNING_SLOTS]
    parents = {p: RECEIPTS[p] for p in (DISTINCT_APPROVAL_QUOTA, ISSUER_ORIGIN, MONITORED_SIGNING_CALLBACK)}
    quota = evidence[DISTINCT_APPROVAL_QUOTA]
    predecessor = evidence[ISSUER_ORIGIN]['cryptoverif']
    joint = predecessor['joint_alarm']
    archive = evidence[MONITORED_SIGNING_CALLBACK]['archive']['archive_calls'][-1]
    game = item['cryptoverif']
    native = item['native']
    expected_scope = {'collision_submissions': 'at most one over the entire probe lifetime, both inputs 161 '
                              'bytes',
     'compiled_physical_game_law': False,
     'deployment_rate': None,
     'extractor': 'extraction::extract',
     'game_cost': 'one joint loss event per complete reduction, under a matched '
                  'chronological game law',
     'identity': 'extraction::common_statement',
     'issuer_granted_by_v1': False,
     'pathwise': 'advantage::quota_or_alarm',
     'production_entry': 'probe::Probe::observe -> setup::test_offer -> client::approve',
     'public_observer': 'observer::Observer distinct approved challenges before Submit',
     'residual': 'union of report-signing quota excess, uncovered quota excess, reached '
                 'comparison hash mismatch',
     'resource': 'distinct prior report-tagged raw signed inputs across enrolled keys and '
                 'all signings',
     'threshold': 'advantage::single_game_floor',
     'uncovered': 'distinct nonces of successful approvals missing enrollment or reached '
                  'verification agreement',
     'verify_submissions': 'one per successful completed approval, zero for rejections'}
    expected_native = {'canonical_sec1_sha256': '9abb80a5678c74dcc9b210a57c52a02a0be5b93533a6c52498b36db984b4ffce',
     'fixture_sha256': 'c9f773ce17c720028abc33639bb4ba3e61077164bbfa410510e4b545d7d1ebfe',
     'malformed_der_rejections': 2,
     'original_sec1_sha256': 'c850a39d88e754d513b8ad0874457ce1dea822fcbe74092c83100b3187932515',
     'selected_policy_approvals_measured': 0,
     'sig_structure_bytes': 4309,
     'sig_structure_sha256': '6851849afb9f9e8ffa57629003d3fc6ba312b419d5ae2df98f4d9ddc5b1e509f',
     'signature_bytes': 96,
     'signature_sha256': '8d01c507e16b0d216b2e1020371b7a0663d8296bbae5a63c4260208f442323db',
     'synthetic_comparison_prefixes': 5120}
    expected_controls = {'charge_repeated_challenge': 'probe::find',
     'credit_unenrolled_leaf': 'advantage::quota_or_alarm',
     'ignore_statement_identity': 'extraction::common_statement',
     'omit_primitive_residual': 'advantage::quota_or_alarm',
     'submit_signature_as_message': 'probe::observe',
     'substitute_signature_for_leaf': 'extraction::extract',
     'use_ideal_scale_for_real': 'advantage::arithmetic'}
    if (item['schema'] != 'approval-statement-reuse/v1' or item['parents_sha256'] != parents
            or item['scope'] != expected_scope or item['semantic_controls'] != expected_controls
            or item['strict_join'] != 738
            or any(item[k] != quota[k] for k in ('production_boundary_tree_sha256','tools_sha256','rustc_sha256'))):
        raise ValueError('approval statement reuse changed its source, scope or checked obligations')
    if (game['query'] != 'event(loss) ==> false' or game['bound'] != joint['bound']
            or game['time_definitions'] != joint['time_definitions'] or len(game['time_definitions']) != 4
            or game['tool_sha256'] != predecessor['tool_sha256']
            or game['library_sha256'] != predecessor['default_cvl_sha256']
            or game['model_sha256'] != evidence[ISSUER_ORIGIN]['inputs_sha256']['proof/binding-monitor/monitor.cv']):
        raise ValueError('approval statement reuse changed its common signing game or resource expression')
    if (native != expected_native or native['canonical_sec1_sha256'] != archive['key']
            or native['sig_structure_sha256'] != archive['message'] or native['sig_structure_bytes'] != archive['bytes']
            or native['signature_sha256'] != archive['signature']):
        raise ValueError('approval statement reuse selected a different archival callback')
    expected_slots = {'alignment': 'report-tagged Sign at its actual chronological ordinal and public key',
     'book': 'resources::replication_capacity',
     'bounded_inventory': 'Nleaf * Nissue',
     'deployed_signature_count': None,
     'external_challenger_realization': True,
     'threshold': 'resources::approval_capacity',
     'weighted_substitution': 'resources::slot_residual'}
    if (slots['schema'] != 'approval-signing-slots/v1' or slots['parent_sha256'] != RECEIPTS[APPROVAL_STATEMENT_REUSE]
            or slots['parent_full_join'] != item['strict_join'] or slots['verified_extension'] != 11
            or slots['strict_join_with_resources'] != item['strict_join'] + 11
            or slots['semantic_controls'] != {'clear_reached_hash_mismatch': 'resources::slot_residual',
     'drop_per_leaf_ceiling': 'resources::replication_capacity',
     'insert_unoccupied_message': 'resources::book_bound',
     'omit_last_signing_ordinal': 'resources::replication_capacity'} or slots['scope'] != expected_slots):
        raise ValueError('approval statement reuse changed the signing-slot capacity')
    selected_slots = {'proof_sha256': RECEIPTS[APPROVAL_SIGNING_SLOTS],
                      'parent_sha256': slots['parent_sha256'], 'scope': expected_slots,
                      'strict_join_with_resources': slots['strict_join_with_resources']}
    return {'proof_sha256': RECEIPTS[APPROVAL_STATEMENT_REUSE], 'parents_sha256': parents,
            'signing_slots': selected_slots, 'scope': expected_scope, 'native': expected_native, 'joint_game_bound': game['bound']}


def selected_distinct_approval_quota(evidence):
    item = evidence[DISTINCT_APPROVAL_QUOTA]
    parent = evidence[FRESH_RESPONDER_TICKETS]
    parents = {p: RECEIPTS[p] for p in (FRESH_RESPONDER_TICKETS, FRESH_ISSUER_RESPONDER, FRESH_ISSUER_COVERAGE)}
    scope = {'bound': 'quota::public_threshold_gap',
     'candidate': 'gate::Limited',
     'concrete_bound': 'gate::capped_gap',
     'concrete_budget': 'gate::certify',
     'deployment_rate': None,
     'issuer_granted_by_v1': False,
     'law': 'separately weighted complete finite stopped trajectories',
     'ledger': 'quota::event_at_cut',
     'observer': 'observer::Observer::observe -> setup::test_offer -> client::approve',
     'ownership': 'tickets::ownership',
     'resource': 'distinct challenge values of eligible post-cut document events',
     'same_physical_ledger_proved': False,
     'visible': 'threshold of distinct approved challenges on the observer-owned client'}
    native = {'issuer_schedules': 12,
     'public_prefix_checks': 16384,
     'thresholds_per_prefix': 5,
     'valid_attestations_measured': 0}
    example = {'both_position_rates': ['1/2', '1/2'],
     'gap': '1/2',
     'ideal_tail': '0',
     'ideal_total': 6,
     'real_tail': '1/2',
     'real_total': 4}
    if (item['schema'] != 'distinct-approval-quota/v1' or item['parents_sha256'] != parents
            or parent['parents_sha256'] != {k: v for k, v in parents.items() if k != FRESH_RESPONDER_TICKETS}
            or item['production_boundary_tree_sha256'] != parent['production_boundary_tree_sha256']
            or item['tools_sha256'] != parent['tools_sha256']
            or item['rustc_sha256'] != evidence[FRESH_ISSUER_RESPONDER]['rustc_sha256']
            or item['strict_join'] != parent['strict_join'] + 25):
        raise ValueError('distinct approval quota changed its original issuer and client joins')
    if (item['scope'] != scope or item['native'] != native or item['example'] != example
            or set(item['semantic_controls']) != {
                'attribute_to_wrong_origin',
                'count_unapproved_challenge',
                'discard_ideal_denominator',
                'drop_positive_row_capacity',
                'erase_unmatched_allowance',
                'spend_past_issuer_cap',
                'use_nonstrict_threshold'}):
        raise ValueError('distinct approval quota changed the public experiment or source evidence')
    return {'proof_sha256': RECEIPTS[DISTINCT_APPROVAL_QUOTA], 'parents_sha256': parents,
            'scope': scope, 'example': example, 'native': native}


def selected_retained_ticket_population(evidence):
    item = evidence[FRESH_RESPONDER_TICKETS]
    responder = evidence[FRESH_ISSUER_RESPONDER]
    coverage = evidence[FRESH_ISSUER_COVERAGE]
    parents = {path: RECEIPTS[path] for path in (FRESH_ISSUER_RESPONDER, FRESH_ISSUER_COVERAGE)}
    scope = item['scope']
    example = item['example']
    if (item['schema'] != 'fresh-responder-tickets/v1' or item['parents_sha256'] != parents
            or item['production_boundary_tree_sha256'] != responder['production_boundary_tree_sha256']
            or item['tools_sha256'] != responder['tools_sha256']
            or responder['parents_sha256'][FRESH_ISSUER_COVERAGE] != RECEIPTS[FRESH_ISSUER_COVERAGE]
            or item['strict_join'] != responder['strict_join'] + 10
            or set(item['semantic_controls']) != {
                'count_stopped_as_retained', 'count_a_weighted_row_once', 'omit_the_unmatched_allowance'}):
        raise ValueError('retained ticket population changed the signed-return witness or its predecessors')
    if (scope['bound'] != 'tickets::required_retained' or scope['ownership'] != 'tickets::ownership'
            or scope['unit'] != 'integer weights of ideal trial rows'
            or scope['selection'] != 'prefer a retained current witness if one exists on the matched run'
            or scope['production_issuer_granted'] is not False or scope['physical_peer_correspondence_proved'] is not False
            or scope['production_allowances'] is not None or example['deployment_rates'] is not None
            or example['credited_minimum'] != coverage['arithmetic']['positive']['fresh_exclusive']
            or example['allowances'] != {'unmatched': 2, 'earlier_only': 1, 'stopped_current': 2}
            or example['retained_minimum'] != max(0, example['credited_minimum'] - sum(example['allowances'].values()))):
        raise ValueError('retained ticket population changed a weighted allowance, worked count or deployment claim')
    return {'proof_sha256': RECEIPTS[FRESH_RESPONDER_TICKETS], 'parents_sha256': parents,
            'scope': scope, 'worked_minimum': example['retained_minimum']}


def selected_fresh_issuer_responder(evidence):
    item = evidence[FRESH_ISSUER_RESPONDER]
    parent = evidence[FRESH_ISSUER_COVERAGE]
    parents = {p: RECEIPTS[p] for p in (FRESH_ISSUER_COVERAGE, MEASURED_SERVICE_PRELUDE)}
    expected_native = {
        'documents': 'invalid public marker bytes',
        'input_lengths': 89,
        'key_slot_pairs': [[41, 2], [41, 7], [63, 12]],
        'output_cuts': 235,
        'paired_prefix_cases': 1002,
    }
    expected_scope = {
        'alternatives': ['earlier authenticated return',
         'local return without transport',
         'local returned retained server transport'],
        'client': 'application::approve -> setup::test_offer -> client::approve',
        'concrete_channel': 'noise::authorized_channel',
        'concurrent_deployment_probability': None,
        'context': 'trusted provisioning label',
        'epoch_separation': 'application::wrong_epoch',
        'exclusive': 'application::exclusive',
        'issuer_prefix': ['unchanged', 'denied', 'missing', 'malformed', 'returned'],
        'join': 'application::fresh_to_responder',
        'key': 'actual generate -> build_responder -> authorized claim',
        'native_successful_attestation_observed': False,
        'noise_constructor': 'noise_nk::generate_keypair -> noise_nk::Handshake::responder',
        'partial_final_flush_has_retained_handle': False,
        'production_issuer_granted': False,
        'provider': ('server::Primitives generate and build_responder; restricted authorize and '
         'issue'),
        'public_caller': 'effects::measured_prelude::respond_observed',
        'requires_distinct_random_keys': False,
    }
    if (item['schema'] != 'fresh-issuer-responder/v1' or item['parents_sha256'] != parents
            or item['strict_join'] != 757 or item['tools_sha256'] != parent['tools_sha256']
            or item['production_boundary_tree_sha256'] != parent['production_boundary_tree_sha256']
            or item['rustc_sha256'] != evidence[MEASURED_SERVICE_PRELUDE]['rustc_sha256']
            or item['inputs_sha256']['tee/boundary/src/effects.rs'] != evidence[MEASURED_SERVICE_PRELUDE]['source_sha256']['effects.rs']
            or item['native'] != expected_native or item['scope'] != expected_scope
            or len(item['semantic_controls']) != 12):
        raise ValueError('fresh issuer responder changed the measured provider, epoch alternatives or retained-state scope')
    return {'proof_sha256': RECEIPTS[FRESH_ISSUER_RESPONDER], 'parents_sha256': parents,
            'production_boundary_tree_sha256': item['production_boundary_tree_sha256'], 'scope': item['scope']}


def selected_fresh_issuer_coverage(evidence):
    item = evidence[FRESH_ISSUER_COVERAGE]
    parents = {p: RECEIPTS[p] for p in (APPROVAL_GAME, ARCHIVE_HISTORY_BOUND, ISSUER_ORIGIN)}
    history = evidence[ARCHIVE_HISTORY_BOUND]
    if (item['schema'] != 'fresh-issuer-coverage-v1' or item['parents_sha256'] != parents
            or history['fixed_history_receipt_sha256'] != RECEIPTS[APPROVAL_GAME]
            or item['tools_sha256'] != history['tools_sha256']
            or item['tools_sha256'] != evidence[ISSUER_ORIGIN]['tools_sha256']
            or item['strict_boundary'] != 682 or item['strict_join'] != 49
            or item['positive_replays'] != 2 or len(item['semantic_controls']) != 12):
        raise ValueError('fresh issuer coverage refers to a different approval test, archive or verifier')
    scope = item['scope']
    if (scope != {'archive_cap': 'sum_h min(weight_h, archive_length_h * conditional_atom_ticket_cap_h)', 'client': 'setup::test_offer -> client::approve', 'entries': ['book::Frozen::after_draw', 'book::Session::ask', 'book::Session::approve', 'coverage::bound_witness', 'coverage::accepted_origin', 'mass::partition', 'mass::ticket_threshold', 'mass::necessary_fresh_mass', 'mass::reference_target'], 'exception': 'accepted production monitor exception outside an archive hit', 'fresh': 'accepted, off archive and exception, with an authenticated post-draw pre-test returned signed input and owning measured epoch', 'ideal_semantics_changed': False, 'measured_issuer_granted': False, 'minimum': 'max(0, ceil(I * (a/R - epsilon) - archive - exception))', 'observable': 'public approval bit', 'production_probability': False, 'unit': 'ideal tickets; R and I are independent population totals; epsilon is an approval probability difference'} or item['arithmetic']['positive']['fresh_exclusive'] != 9
            or item['arithmetic']['zero']['required'] != 0 or item['arithmetic']['exhaustive_fraction_cases'] != 22680):
        raise ValueError('fresh issuer coverage differs on the online witness, overlap, error units or setup grant')
    return {'proof_sha256': RECEIPTS[FRESH_ISSUER_COVERAGE], 'parents_sha256': parents,
            'production_boundary_tree_sha256': item['production_boundary_tree_sha256'], 'scope': scope}


def selected_shared_online_application_driver(evidence):
    item = evidence[SHARED_ONLINE_APPLICATION_DRIVER]
    packet, observer = (evidence[p] for p in (ISSUER_PACKET_APPLICATION, ONLINE_APPLICATION_PREFIX_DRIVER))
    if (item['schema'] != 'shared-online-application-driver/v1' or
            item['parents_sha256'] != {p: RECEIPTS[p] for p in (ISSUER_PACKET_APPLICATION, ONLINE_APPLICATION_PREFIX_DRIVER)}
            or item['tools_sha256'] != packet['tools_sha256'] or item['tools_sha256'] != observer['tools_sha256']
            or item['strict_prerequisites'] != packet['strict_prerequisites']
            or item['strict_query_driver'] != packet['strict_query_driver']
            or item['strict_join'] <= packet['strict_join'] or item['strict_executable'] <= observer['strict_including_dependencies']):
        raise ValueError('shared online application driver refers to a different stopped law or verifier')
    s, ex = item['scope'], item['compiled_examples']
    if (s != {'deployment_probability': None, 'direct_guess_denominator': '2*A*B*W', 'direct_guess_excess': 'B*dL+A*B*M+A*dR', 'efficient_deployment_compiler_proved': False, 'entry_theorem': 'shared_application::shared', 'executable': 'common_driver::Driver::observe', 'family_theorem': 'common_driver::uniform', 'hidden_functionality_simulated': False, 'initializer_space': 4294967296, 'initializer_words': 1, 'input_law': 'fresh uniform u32 independent of the common fixed flip tape', 'max_band_probes': 'H*Bmax', 'max_bit_queries': 'H', 'output': 'stopped public observation', 'per_arm': '(N-j)*(2*d+A*M)+2*A*W*j', 'per_arm_denominator': '2*A*W*N', 'rejection_mass': 'j=(2^32 mod public_table_mass)', 'setup': 'one fixed observed public prefix per conditional fibre, preserved on rejection', 'uniformity': 'one public compiler/install before hidden inputs, arm and final test; conditional next-law calibration for every admitted pair'} or item['staged_entry_sha256'] != '7dd1d2c8708678b449597679c41d58838bc75c5b0c54ae4f0ce6e2310c37f6fb' or ex['common_weight'] != 3
            or ex['paired_reference_yes'] != [[2, 2], [3, 1], [1, 3]] or ex['first_rejection'] != 2**32-1
            or ex['public_prefixes'] != [17, 23] or ex['compiled_observations'] != 28
            or ex['active_cases_and_reject_votes'] != 258
            or sorted(item['semantic_controls']) != ['assume_uncalibrated_table', 'drop_half_the_reference_budget', 'drop_initializer_rejection', 'lose_existing_public_observation', 'replace_the_joint_reference']):
        raise ValueError('shared online application driver changes the public installation, denominator or rejection')
    return {'proof_sha256': RECEIPTS[SHARED_ONLINE_APPLICATION_DRIVER],
            'public_driver': s['executable'], 'application_theorem': s['entry_theorem'],
            'fixed_public_family': s['family_theorem'], 'arm_numerator': s['per_arm'],
            'arm_denominator': s['per_arm_denominator'], 'direct_guess_denominator': s['direct_guess_denominator'],
            'initial_draws': s['initializer_words'], 'queries': s['max_bit_queries'], 'band_probes': s['max_band_probes'],
            'production_probability': s['deployment_probability'], 'interactive_private_simulation': s['hidden_functionality_simulated']}


def selected_entropy_key_hazards(name, service, client, evidence):
    item = evidence[ENTROPY_KEY_HAZARDS]
    parents = item['parents_sha256']
    if (item['schema'] != 'entropy-key-hazards/v1' or (item['images']['client'], item['images'][name]) != (client, service)
            or item['images'] != evidence[CAUSAL_ISSUED_APPLICATION]['images']
            or parents[P384_CTR_DEVICE_FALLBACK] != RECEIPTS[P384_CTR_DEVICE_FALLBACK]
            or parents[CAUSAL_ISSUED_APPLICATION] != RECEIPTS[CAUSAL_ISSUED_APPLICATION]
            or item['public_setter_runs'][name]['elf_sha256'] != service):
        raise ValueError('entropy/key comparison changes the selected images, source or public outputs')
    keys = ('parents_sha256', 'images', 'native_ranges', 'public_setter_runs', 'source_publications', 'staged_sha256',
            'strict_verus', 'semantic_controls', 'public_examples', 'input_controls', 'scope')
    checked = json.dumps([item[k] for k in keys], sort_keys=True).encode()
    if hashlib.sha256(checked).hexdigest() != '5778573bd12f9d334447a08b10e08581b4ed68dc051cba9eda11c81925fce497':
        raise ValueError('entropy/key comparison changes the verified first charges or conditional premise')
    return {'proof_sha256': RECEIPTS[ENTROPY_KEY_HAZARDS], 'primary_source_sha256': parents[P384_CTR_DEVICE_FALLBACK],
            'strict_verus': item['strict_verus'], 'scope': item['scope'], 'public_example': item['public_examples'][name]}


def selected_stopped_entropy_application(name, service, client, evidence):
    item = evidence[STOPPED_ENTROPY_APPLICATION]
    risk = evidence[ENTROPY_KEY_HAZARDS]
    workload = evidence[JOINT_WORKLOAD_REFINEMENT]
    execution = evidence[ISSUED_EXECUTION_HISTORY]
    profile = item["profiles"][name]
    r = profile["pricing"]
    alternate = profile["excluded_duplicate_policy"]
    if (item["schema"] != "stopped-entropy-application/v1" or
            item["parents_sha256"] != {k:RECEIPTS[k] for k in (ENTROPY_KEY_HAZARDS, JOINT_WORKLOAD_REFINEMENT, ISSUED_EXECUTION_HISTORY)} or
            item["images"] != risk["images"] or (item["images"]["client"],item["images"][name]) != (client,service) or
            item["tools_sha256"] != execution["tools_sha256"] or item["rustc_sha256"] != execution["rustc_sha256"] or
            item["strict_no_cheating"] != 214 or len(item["proof_controls"]) != 8 or len(item["input_controls"]) != 18 or
            any(item["staged_sha256"][p] != risk["staged_sha256"][p] for p in ("accounting.rs","aliases.rs","frontier.rs","pool.rs","quotient.rs","observation.rs","public_price.rs")) or
            any(item["staged_sha256"][p] != execution["staged_sha256"]["workload"][p] for p in ("bridge.rs","joint.rs","portable.rs","population.rs")) or
            r["profile"] != name or r["selected_game_sha256"] != workload["profiles"][name]["selected_game_sha256"] or
            r["common_weight"] != workload["profiles"][name]["common_weight"] or r["common_weight"] != 48 or
            r["initial_refusal_counts"] != workload["profiles"][name]["first_refusal_weight"] or
            (r["device_accepts"],r["final_accepts_interval"]) != (39,[31,39]) or
            r["raw_parent_fees"] != {"model":5,"execution":7,"entropy":10,"final_observed_or_unknown":10} or
            r["disjoint_fees"] != {"model":5,"execution":2,"refusal":2,"different_key":1,"unexplained_or_unknown":1} or
            r["new_union_tickets"] != sum(r["disjoint_fees"].values()) or
            r["raw_entropy"]["weight"] != r["common_weight"] or r["raw_entropy"]["charged"] != 10 or
            r["application"] != {"ordinary_cost_common_tickets":21,"gap_common_tickets":32,"fair_guess_upper":"5/6"} or
            (alternate["raw_repeat"],alternate["paid_after_prior_losses"],alternate["all_stage_units"]) != (29,20,30) or
            profile["unpriced_application"] is not None or r["production_epsilon"] is not None or item["scope"]["production_epsilon"] is not None or
            item["scope"]["joint_source_and_endpoint_correspondence"] != "required" or item["scope"]["deployment_weights"] is not None):
        raise ValueError("stopped entropy application changed its entropy/key, joint workload refinement, issued execution history, or unconditioned charges")
    return {"proof_sha256":RECEIPTS[STOPPED_ENTROPY_APPLICATION], "client_sha256":client,"service_sha256":service,
            "selected_game_sha256":r["selected_game_sha256"],"strict_no_cheating":item["strict_no_cheating"],
            "example_common_weight":r["common_weight"],"example_disjoint_fees":r["disjoint_fees"],
            "example_final_vote_interval":r["final_accepts_interval"],"example_conditional_fair_guess":r["application"]["fair_guess_upper"],
            "production_epsilon":item["scope"]["production_epsilon"]}


def selected_joint_workload_refinement(name, service, client, evidence):
    r = evidence[JOINT_WORKLOAD_REFINEMENT]
    ordinary = evidence[RELEASE_WORKLOAD_ESTIMATE]
    issued = evidence[INTERLEAVED_ISSUED_APPLICATION]
    row = r["profiles"][name]
    parent = ordinary["examples"]["profiles"][name]
    if (r["schema"] != "joint-workload-refinement/v1" or
            r["parents_sha256"] != {p: RECEIPTS[p] for p in (RELEASE_WORKLOAD_ESTIMATE, INTERLEAVED_ISSUED_APPLICATION, SETUP_POPULATION)} or
            r["tools_sha256"] != issued["tools_sha256"] or r["rustc_sha256"] != issued["rustc_sha256"] or
            r["inherited_strict_no_cheating"] != issued["imported_strict_no_cheating"] or
            r["strict_no_cheating"] != 117 or len(r["semantic_controls"]) != 6 or len(r["rejected_inputs"]) != 16 or
            (parent["service_sha256"], parent["client_sha256"]) != (service, client) or
            row["profile"] != name or row["selected_game_sha256"] != ordinary["selected_game_sha256"] or
            (row["ordinary_weight"], row["first_refusal_weight"], row["signed_original_packet_allowance"]) !=
            (parent["weight_per_arm"], parent["first_refusal_weight"], parent["test_packet_allowance"]) or
            (row["common_weight"],row["source_scale"],row["target_scale"],row["independent_target_weight"]) != (48,3,1,48) or
            row["strata"] != {"matched/refused":6,"matched/survived":30,"other/refused":3,"other/survived":9} or
            row["ordinary_accepts"] != {"left":13,"right":13} or row["issued_accepts"] != 34 or
            row["new_right_edge_impact_weight"] != 5 or row["right_edge_gap_upper"] != "5/48" or
            row["application"] != {"common_gap_tickets":26,"parent_original_gap_tickets":7,"fair_guess_upper":"37/48"} or
            row["production_epsilon"] is not None or row["unpriced_application"] is not None or
            r["scope"]["production_epsilon"] is not None or r["scope"]["deployment_population"] is not None or
            r["scope"]["joint_packet_association"] != "required" or r["scope"]["edge"] != "outer_reference_to_issued" or
            any(r["ordinary_recording"][k] != issued["ordinary"][k] for k in
                ("repetitions","logical_addresses","protected_owners","header_cuts","test_only_non_nitro_policy","result")) or
            any(r["staged_sha256"][m] != issued["staged_sha256"][m]
                for m in ("dispatch.rs","history.rs","physical.rs","endpoint.rs","finite_oracle.rs"))):
        raise ValueError("joint workload refinement changed its interleaved issued application, marginal, scope, or single-edge accounting")
    return {"proof_sha256": RECEIPTS[JOINT_WORKLOAD_REFINEMENT], "parents_sha256":r["parents_sha256"],
            "selected_game_sha256":row["selected_game_sha256"], "client_sha256":client,"service_sha256":service,
            "strict_no_cheating":r["strict_no_cheating"],"edge":r["scope"]["edge"],
            "fixture_common_weight":row["common_weight"],"fixture_outer_edge_weight":row["new_right_edge_impact_weight"],
            "fixture_conditional_fair_guess":row["application"]["fair_guess_upper"],"production_epsilon":None}


def selected_release_workload_estimate(name,service,client,evidence):
    r=evidence[RELEASE_WORKLOAD_ESTIMATE]
    o=evidence[PACKET_ODH_EXTRACT]
    g=evidence[PACKET_UNIFORM_SIZE_GUARD]
    f=r['formal']
    ex=r['examples']
    native=evidence[OFFER_VERIFY_BUDGET]
    parents=(NATIVE_REFERENCE_APPROVAL,PACKET_ODH_EXTRACT,PACKET_UNIFORM_SIZE_GUARD,
             SIGNING_REGISTRY_BUDGET,OFFER_VERIFY_BUDGET,APPLICATION_RISK)
    if (r['schema']!='fv-zdr-release-workload-estimate-v1' or r['parents_sha256']!={k:RECEIPTS[k] for k in parents}
            or r['selected_game_sha256']!=o['selected_game_sha256'] or r['selected_game_sha256']!=g['selected_game_sha256']
            or f['tools_sha256']!=g['tools_sha256'] or (f['parent_obligations'],f['strict_obligations'])!=(g['strict']['gate'],84)
            or len(f['proof_mutations'])!=5 or r['production_probability'] is not None
            or r['registry_event_added_to_application'] is not False or len(ex['rejected'])!=16
            or set(ex['profiles'])!={'original','framed'} or ex['no_matched_open_without_packet']!='17/32'):
        raise ValueError('workload integration changed its program, evidence or application scope')
    port=f['ordinary_packet_port']
    if (port['per_arm_weight']!=11 or port['first_refusal_weights']!=[g['fixture']['arms'][b]['first_cut'] for b in ('false','true')]
            or port['same_public_prefix_and_answers'] is not True or port['counter_only_cut_after_forwards']!=4):
        raise ValueError('workload integration changed its reached packet forwards')
    row=ex['profiles'][name]
    counts=row['signed_counts']
    wt=2*counts['#c_config_initiator']*counts['n_C']
    if ((row['client_sha256'],row['service_sha256'])!=(client,service) or client!=native['client_sha256']
            or (row['weight_per_arm'],row['first_refusal_weight'],row['test_packet_allowance'],row['test_application_upper'])!=(16,[2,3],5,'23/32')
            or row['unpriced_application_upper'] is not None or wt!=4 or counts['n_S']!=3
            or row['signed_multiplicities']!={'dh_extract_units':wt,'hmac_expansion_units':wt*(counts['n_S']+2),
                                              'hmac_oracle_calls':2*wt*(counts['n_S']+2)}
            or row['native']!={'maximum_started_per_run':2,'source_dispatch_ceiling':2*native['maximum_checks_per_started_attempt'],
                               'source_signed_bytes_ceiling':2*native['maximum_signed_input_bytes_per_attempt'],
                               'maximum_single_preimage':native['maximum_cose_input_bytes']}
            or row['archived_native']!={'cpus':['cortex-a53','max'],'per_observed_run':
                   {'started':1,'outcome':'root_rejection','submitted_p384_checks':0,'signed_preimage_bytes':0},'production_weight':None}
            or row['separate_registry_signed_counts']['Nverify']!=35):
        raise ValueError('workload integration changed verifier starts, signed weights or application charges')
    return {'proof_sha256':RECEIPTS[RELEASE_WORKLOAD_ESTIMATE],'selected_game_sha256':r['selected_game_sha256'],
            'client_sha256':client,'service_sha256':service,'application_entry':'setup_population_complete',
            'strict_obligations':f['strict_obligations'],'original_arm_first_refusals':port['first_refusal_weights'],
            'fixture_signed_units':row['signed_multiplicities'],'production_probability':r['production_probability'],
            'registry_event_added_to_application':r['registry_event_added_to_application']}


def selected_packet_odh_extract(evidence):
    x=evidence[PACKET_ODH_EXTRACT]
    prior=evidence[HASH_COLLISION]
    h=evidence[HKDF_PRF]
    s=x['strict']
    cv=x['cv']
    cost=x['pricing']
    row=cost['row']
    scope=x['scope']
    if (x['schema']!='packet-odh-caller-salt-extract-v1' or x['selected_game_sha256']!=prior['selected_game_sha256']
            or x['parents_sha256']!={p:RECEIPTS[p] for p in (HASH_COLLISION,HKDF_PRF)}
            or any(s[k]!=h['strict'][k] for k in ('tools_sha256','actual_sources_sha256','signed_source_sha256','signed_expression_sha256'))
            or s['parent_obligations']!=[h['strict']['source_obligations'],h['strict']['article_obligations']]
            or s['article_obligations']!=24 or len(s['rejected'])!=6
            or (cv['games'],cv['source_game'],cv['leaf'],cv['operation'])!=(140,9,18,'prf_odh(HKDF8)')
            or cv['exponents']!=['E_i_priv_2','S_r_priv_2'] or len(cv['rejected'])!=2
            or cv['time_1_sha256']!=prior['cv']['signed_aliases_sha256']['time_1']
            or any(cv[k]!=prior['cv'][k] for k in ('library_sha256','tool_sha256'))
            or cv['mmPRF_ODH_macro_sha256']!='deadd71dfd8348c98e129b8f45177d4f615db2015e02a9d5adf65c5a549dd01b'
            or scope['remaining']!='HMAC-SHA256-caller-salt-on-hidden-DH-vs-consistent-independent-PRKs-with-both-full-related-HKDF-oracles'
            or scope['hmac']!=h['scope']['ordinary_primitive'] or scope['preserved_signed_time'] is not True
            or scope['side_oracles']!='both, real complete HKDF on non-equivalent shared points'
            or any(scope[k] is not None for k in ('actual_dh_extract_upper','actual_hmac_advantages','real_uniform_exponent_source','original_packet_upper'))
            or any(cost[k] is not None for k in ('real_dh_extract_upper','concrete_hmac_rates','production_estimate'))
            or cost['retained_first_refusals'] is not True or len(cost['rejected'])!=8
            or x['runtime']['two_sided_adaptive_hybrid_checks']!=120 or x['runtime']['synthetic_unequal_equivalent_names'] is not True):
        raise ValueError('DH-Extract changes the game, oracles or conditional security scope')
    old=prior['pricing']['prf_odh']
    if (row['signed_call']!='pPRF_ODH(time_1, n_S + 2, 1 + n_S)' or row['game']!=9 or row['leaf']!=old['leaf']
            or row['quota']!=old['local_queries'] or row['time']!=old['time'] or row['time_upper'] is not None
            or row['weight']!=old['weighted_units'] or old['real_upper'] is not None or len(row['expand'])!=5
            or row['extract']!={'primitive':scope['remaining'],'slot':None,'prk_queries':5,'full_related_queries':4,
                                 'local_hmac_calls':10,'local_sha256_blocks':40}):
        raise ValueError('DH-Extract changes the original Game 9 quotas')
    combined=10
    for j,test in enumerate(row['expand']):
        local=12+2*(4-j)
        if test!={'primitive':scope['hmac'],'slot':j,'challenge_queries':2,'challenge_message_bytes':[1,33],
                  'dh_exponents_sampled':2,'public_powers':2,'side_dh_evaluations':4,'local_hmac_calls':local,
                  'local_sha256_blocks':4*local,'local_random_bytes_excluding_setup':32*(4+j)}:
            raise ValueError('DH-Extract changes an ordinary HMAC tester or its side-oracle overhead')
        combined+=local
    if ((cost['extract_weight'],cost['expansion_weight'],cost['weighted_challenge_hmac_queries'],
         cost['weighted_local_hmac_calls_across_six_testers'],cost['weighted_expansion_side_dh_evaluations'])!=(12,60,120,12*combined,240)):
        raise ValueError('DH-Extract changes weighted resource counts')
    return {'proof_sha256':RECEIPTS[PACKET_ODH_EXTRACT],'selected_game_sha256':x['selected_game_sha256'],
            'signed_slot':18,'target_and_related_quotas':row['quota'],'extract_weight':cost['extract_weight'],
            'expansion_hmac_weight':cost['expansion_weight'],'weighted_hmac_oracle_calls':cost['weighted_challenge_hmac_queries'],
            'scope':scope}


def selected_hash_collision(evidence):
    x=evidence[HASH_COLLISION]
    h=evidence[HKDF_PRF]
    signed=evidence[LENGTH_DUMMY]['packet']
    price=x['pricing']
    s=x['strict']
    src=x['source']
    cv=x['cv']
    proof=x['scope']
    native='experiments/static-sha256/client-initial-sha-evidence.json'
    maxbytes=2**61-1
    cap=2**56+2
    validator={'compression_calls':cap,'submitted_bytes':2*maxbytes,'padded_block_bytes':64*cap,
               'compression_input_bytes':96*cap,'sha256_rounds':64*cap}
    if (x['schema']!='packet-hash-collision-v1' or x['selected_game_sha256']!=h['selected_game_sha256']
            or x['selected_game_sha256']!=signed['game_sha256']
            or x['parents_sha256']!={HKDF_PRF:RECEIPTS[HKDF_PRF],LENGTH_DUMMY:RECEIPTS[LENGTH_DUMMY],
                                     native:'8896557c9eb4952896375599a044cf953875cba61997b663b93834e2e02a7850'}
            or any(s[k]!=h['strict'][k] for k in ('tools_sha256','signed_expression_sha256','signed_source_sha256','actual_sources_sha256'))
            or (s['source_obligations'],s['article_obligations'],len(s['rejected']))!=(40,27,6)
            or cv['games']!=140 or len(cv['rejected'])!=2 or cv['library_sha256']!=signed['library_sha256']
            or cv['tool_sha256']!=signed['tool_sha256'] or len(cv['role_definitions'])!=10
            or src['source_role']!={'field_bytes':[32,32,32,16,32,16],'hash_calls':6,'submitted_bytes':352,'compression_calls':10}
            or src['original_client_sha256']!='4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38'
            or src['original_client_initial_words']!='90dadf48412d9e95aaf766d98828254783af3899bef59445a804a7bf5a6edaa6'
            or any(src['adapter_sha256'][p]!=evidence[SOURCE_TRANSPORT_HANDOFF]['input_sha256'][p] for p in
                   ('tee/src/noise.rs','tee/vendor/snow/src/resolvers/default.rs'))
            or price['weight']!=28 or h['pricing']['other_unpriced_non_chacha_weight']-price['weight']!=12
            or price['unpriced_original_weight']!=104 or price['full_input_domain_per_pair']!=validator
            or price['complete_validator_only_distinct_query_ceiling']!=cap or len(price['rejected'])!=8
            or price['retained_first_refusals'] is not True or price['actual_fixed_compression_upper'] is not None
            or price['production_estimate'] is not None or proof!={'public_key_representation_external':True,
               'valid_FIPS_domain_external':True,'complete_adversary_query_budget_external':True,
               'real_fixed_compression_upper':None,'real_to_ideal_collision_transfer':None,'mmPRF_ODH_upper':None,'production_estimate':None}):
        raise ValueError('hash collision changes the source, signed positions or security premise')
    expected=[(3,54,13),(8,34,9),(9,31,8),(11,27,6),(15,13,4),(16,11,3),(17,10,2),
              (20,81,18),(27,94,23),(28,92,22),(29,91,21),(31,118,31),(32,116,30),(33,115,29)]
    aliases=['time_'+str(n) for _,_,n in expected]+['time_1']
    if (len(price['rows'])!=14 or cv['signed_aliases_sha256']!={k:hashlib.sha256(signed['time_aliases'][k].encode()).hexdigest() for k in aliases}):
        raise ValueError('hash collision aliases differ from the actual CryptoVerif proof')
    total=0
    group=0
    for row,(leaf,g,n) in zip(price['rows'],expected):
        alias='time_'+str(n)
        call='P_hash('+alias+')'
        step='expand' if g in (11,92,116) else 'simplify (non-expanded game)' if g in (10,27,31,54,91,115) else 'simplify'
        atoms=row['hash_work_already_in_signed_time']
        if (row['leaf']!=leaf or row['game']!=g or row['original_call']!=call or row['time']!=alias or row['time_upper'] is not None
                or row['weight']!=2 or row['fips_validator_ceiling']!=validator or row['initial_distinct_queries_upper'] is not None
                or cv['selected'][str(leaf)]!={'game':g,'time':alias,'step':step} or ('2 * '+call) not in signed['bit_secrecy']
                or any(v['atom'] not in signed['time_aliases'][alias] for v in atoms)
                or sum(v['calls'] for v in atoms)!=(19 if g in (115,116,118) else 21)
                or any(v['blocks_if_group_encoded_32_bytes']!=(2*v['calls'] if v['atom']=='time(hash, length(G_to_bitstring))' else None) for v in atoms)):
            raise ValueError('hash collision changes a signed tester workload')
        total+=2*sum(v['calls'] for v in atoms)
        group+=2*sum(v['blocks_if_group_encoded_32_bytes'] or 0 for v in atoms)
    odh=price['prf_odh']
    if ((total,group)!=(576,716) or total!=price['hash_calls_already_in_fourteen_signed_times_weighted']
            or group!=price['known_group_blocks_in_signed_times_weighted_if_32_bytes'] or odh['leaf']!=18 or odh['weighted_units']!=12
            or odh['time']!='time_1' or odh['local_queries']!=[5,4] or odh['real_upper'] is not None
            or '2 * #c_config_initiator * n_C * pPRF_ODH(time_1, n_S + 2, 1 + n_S)' not in signed['bit_secrecy']):
        raise ValueError('hash collision changes the remaining PRF-ODH or duplicated hash accounting')
    return {'proof_sha256':RECEIPTS[HASH_COLLISION],'selected_game_sha256':x['selected_game_sha256'],
            'signed_weight':28,'preexisting_timed_hash_calls':total,'two_candidate_compression_ceiling':cap,
            'source_role':src['source_role'],'prf_odh':odh,'scope':proof}


def selected_hkdf_prf(evidence):
    x=evidence[HKDF_PRF]
    pv=evidence[TRAFFIC_PRIVACY]
    signed=evidence[LENGTH_DUMMY]['packet']
    work=x['pricing']
    s=x['scope']
    strict=x['strict']
    cv=x['cv']
    if (x['schema']!='packet-hkdf-prf-v1' or x['selected_game_sha256']!=signed['game_sha256']
            or x['selected_game_sha256']!=pv['selected_game_sha256']
            or x['parents_sha256']!={p:RECEIPTS[p] for p in (TRAFFIC_PRIVACY,SOURCE_TRANSPORT_HANDOFF,HASH_CARRIER)}
            or strict['signed_expression_sha256']!=pv['strict']['signed_expression_sha256']
            or strict['signed_source_sha256']!=pv['strict']['signed_source_sha256']
            or strict['tools_sha256']!=pv['strict']['tools_sha256'] or strict['source_obligations']!=40
            or strict['article_obligations']!=36 or len(strict['rejected'])!=6
            or strict['actual_sources_sha256']!={p:evidence[k][key][p] for p,k,key in [
                ('tee/boundary/src/noise_nk.rs',SOURCE_TRANSPORT_HANDOFF,'input_sha256'),
                ('tee/boundary/src/challenge_sampling.rs',HASH_CARRIER,'inputs_sha256')]}
            or cv['games']!=140 or len(cv['rejected'])!=2 or cv['library_sha256']!=signed['library_sha256']
            or cv['tool_sha256']!=signed['tool_sha256'] or len(work['rows'])!=7 or len(work['rejected'])!=7
            or s['ordinary_primitive']!='HMAC-SHA256-single-uniform-32-byte-key-vs-lazy-random-function'
            or s['ideal_expansion_gap']!='0' or s['random_key_collision_surcharge']!='0'
            or s['encoded_group_domain_external'] is not True or s['production_estimate'] is not None or s['real_hmac_advantage'] is not None
            or s['PRF_ODH_changed'] is not False or s['SHA256_collision_changed'] is not False
            or work['real_hmac_advantages'] is not None or work['verified_runtime_prices'] is not None
            or work['retained_first_refusals'] is not True or work['signed_certificate_checked'] is not True
            or work['upstream_ideal_subtotal']!=pv['pricing']['unchanged_ideal_subtotal']):
        raise ValueError('HKDF PRF changes the signed proof, source or security scope')
    params=[(1,62,'time_15','1','#c_resp2init_recv',2),(2,58,'time_14','1','#c_resp2init_recv',2),
            (4,53,'time_12','1','#c_init2resp_recv',4),(5,49,'time_11','1','#c_init2resp_recv',4),
            (6,45,'time_10','1','#c_init2resp_recv',4),(10,30,'time_7','n_S + 1','#c_config_initiator',6),
            (13,26,'time_5','1 + n_S','#c_init2resp_recv',4)]
    total=dict.fromkeys(('challenge_queries','local_hmac_calls','local_sha256_blocks','random_bytes'),0)
    outer=inner=0
    for r,(i,g,t,slots,port,weight) in zip(work['rows'],params):
        one=slots=='1'
        fn='HKDF2' if one else 'HKDF1'
        q=1 if one else 4
        call=f'Pprf({t}, {slots})'
        if (cv['selected'][str(i)]!={'game':g,'time':t,'function':fn,'queries':slots,'coefficient':'2 * '+port}
                or r['leaf']!=i or r['original_call']!=call or '2 * '+port+' * '+call not in signed['bit_secrecy']
                or r['selected']!=fn or r['time']!=t or r['time_upper'] is not None or r['weight']!=weight
                or r['local_queries']!=q or r['game']!=g or r['multiple_input_encoding_fidelity_required']!=(q>1)
                or r['primitive']!=s['ordinary_primitive'] or len(r['tests'])!=q+1):
            raise ValueError('HKDF PRF changes a signed position')
        for number,u in enumerate(r['tests']):
            index=number-1
            ext=number==0
            hmac=2*q if ext else 2*(q-index-1)
            expected={'phase':'extract' if ext else 'expand','slot':None if ext else index,
                      'challenge_queries':q if ext else 2,'query_bytes':[0,32] if ext else [1,33],
                      'local_hmac_calls':hmac,'local_sha256_blocks':4*hmac,'random_bytes':0 if ext else 32*(q+index-1)}
            if u!=expected:raise ValueError('HKDF PRF changes a tester work bound')
            for k in total:total[k]+=weight*u[k]
        outer+=weight
        inner+=weight*q
    if (total!=work['weighted_resources'] or (outer,inner)!=(26,56) or outer!=work['extract_tester_weight']
            or inner!=work['expand_tester_weight'] or work['hkdf_weight']!=outer
            or pv['pricing']['other_unpriced_weight']-outer!=work['other_unpriced_non_chacha_weight']
            or total!={'challenge_queries':168,'local_hmac_calls':232,'local_sha256_blocks':928,'random_bytes':5760}):
        raise ValueError('HKDF PRF changes the weighted metered resource totals')
    return {'proof_sha256':RECEIPTS[HKDF_PRF],'selected_game_sha256':x['selected_game_sha256'],'signed_positions':[r['leaf'] for r in work['rows']],
            'extraction_tester_weight':outer,'expansion_tester_weight':inner,'weighted_resources':total,'scope':s}


def selected_traffic_privacy(evidence):
    x=evidence[TRAFFIC_PRIVACY]
    empty=evidence[EMPTY_HANDSHAKE_PRIVACY]
    exposed=evidence[PACKET_EXPOSED_TESTER_WORK]
    guard=evidence[PACKET_UNIFORM_SIZE_GUARD]
    signed=evidence[LENGTH_DUMMY]['packet']
    s=x['scope']
    p=x['pricing']
    cv=x['cv']
    if (x['schema']!='packet-traffic-privacy-v1' or x['selected_game_sha256']!=signed['game_sha256']
            or x['selected_game_sha256']!=empty['selected_game_sha256']
            or x['parents_sha256']!={k:RECEIPTS[k] for k in (EMPTY_HANDSHAKE_PRIVACY,PACKET_EXPOSED_TESTER_WORK,PACKET_UNIFORM_SIZE_GUARD)}
            or x['strict']['parent_obligations']!=exposed['strict_verus_obligations']
            or x['strict']['tools_sha256']!=exposed['tools_sha256'] or x['strict']['article_obligations']!=39
            or x['strict']['signed_source_sha256']!=empty['strict']['signed_source_sha256']
            or len(x['strict']['rejected'])!=6 or cv['games']!=140 or len(cv['rejected'])!=3
            or cv['library_sha256']!=signed['library_sha256'] or cv['cryptoverif_sha256']!=signed['tool_sha256']
            or cv['macro_normalized_sha256']!=empty['cv']['macro_normalized_sha256']
            or s['ideal_privacy_gap']!='0' or s['generic_ad_bytes']!=2**64-1 or s['maximum_queries_per_local_key']!=1
            or s['prp_switching_charge']!='0' or s['real_privacy_certified_by_default'] is not False
            or s['deployment_estimate'] is not None or p['actual_work_time'] is not None or p['actual_primitive_advantages'] is not None):
        raise ValueError('traffic privacy changes the signed primitive, scope or strict proof')
    if (p['unpriced_active']!=empty['pricing']['unpriced_remaining_active'] or p['unpriced_weight']!=empty['pricing']['unpriced_remaining_weight']
            or p['unchanged_ideal_subtotal']!=empty['pricing']['refined_guarded_intercept']
            or p['other_unpriced_weight']!=66 or p['nine_integrity_tester_weight']!=30 or p['four_privacy_tester_weight']!=16
            or p['priced_substitution_fixture'] is not True or len(p['controls'])!=6 or len(p['rows'])!=2):
        raise ValueError('traffic privacy misprices the signed unresolved terms')
    for row,(i,g,m,t,role,q,mac,abort) in zip(p['rows'],[(34,122,'plaintext_4','time_35','request_send',258,1027,'repeated_nonce_5'),
            (35,127,'plaintext_7','time_36','response_send',962,3842,'repeated_nonce_6')]):
        leaf=cv['leaves'][str(i)]
        call=f'P_enc({t}, n_M, maxlength(game {g}: {m}))'
        if (row['leaf']!=i or row['call']!=call or row['weight']!=4 or row['time_alias']!=t
                or '2 * #c_init2resp_recv * '+call not in signed['bit_secrecy'] or row['signed_time_upper'] is not None
                or row['plaintext_upper']!=guard['ranges'][role][1] or row['generic_ad_upper']!=2**64-1
                or row['primitive']!='ChaCha20-IETF-full-block-vs-random'
                or row['concrete_sender_work']['full_block_queries']!=q or row['generic_test_work']['full_block_queries']!=q
                or row['concrete_sender_work']['poly1305_blocks']!=mac or row['generic_test_work']['poly1305_blocks']!=mac+2**60
                or leaf!={'game':g,'time':t,'cipher_binder':m,'nonce':'nonce_0','associated_data_bytes':0,
                          'actual_result':'counter, ciphertext, framed ciphertext','event':abort,'signed_coefficient':'2 * #c_init2resp_recv'}):
            raise ValueError('traffic privacy changes a signed leaf or a tester work bound')
    return {'proof_sha256':RECEIPTS[TRAFFIC_PRIVACY],'selected_game_sha256':x['selected_game_sha256'],
            'rows':p['rows'],'ideal_privacy_gap':s['ideal_privacy_gap'],'real_advantage':p['actual_primitive_advantages'],
            'four_privacy_tester_weight':p['four_privacy_tester_weight'],'scope':s}


def selected_empty_handshake_privacy(evidence):
    x=evidence[EMPTY_HANDSHAKE_PRIVACY]
    parent=evidence[PACKET_PRIMITIVE_CERTIFICATES]
    signed=evidence[LENGTH_DUMMY]['packet']
    scope=x['scope']
    a=x['pricing']
    if (x['schema']!='packet-empty-handshake-privacy-v1' or x['selected_game_sha256']!=parent['selected_game_sha256']
            or x['selected_game_sha256']!=signed['game_sha256']
            or x['parents_sha256']!={k:RECEIPTS[k] for k in (PACKET_PRIMITIVE_CERTIFICATES,SOURCE_TRANSPORT_HANDOFF,LENGTH_DUMMY)}
            or x['strict']['signed_source_sha256']!=parent['strict']['signed_source_sha256'] or x['strict']['signed_obligations']!=135
            or x['strict']['article_obligations']!=5 or len(x['strict']['controls'])!=4
            or x['strict']['tools_sha256']!=parent['strict']['tools_sha256'] or x['cv']['games']!=140
            or x['cv']['library_sha256']!=signed['library_sha256'] or x['cv']['cryptoverif_sha256']!=signed['tool_sha256']
            or len(x['cv']['controls'])!=4 or scope['real_cipher_oracle_advantage']!='0'
            or scope['zero_rows']!=[36,37] or scope['one_query_per_local_key'] is not True or scope['handshake_plaintext_bytes']!=0
            or scope['remaining_traffic_privacy']!=[34,35] or scope['arbitrary_common_key_and_context'] is not True
            or scope['nine_integrity_terms_changed'] is not False or scope['deployment_estimate'] is not None):
        raise ValueError('empty handshake privacy changes the selected real-cipher game, proof or scope')
    rows=x['cv']['selected']
    if set(rows)!={'36','37'}:raise ValueError('empty handshake privacy changes the selected indices')
    for i,t,g,binder,port,count in [(36,'time_37',132,'payload2_1','#c_init2resp_recv',2),
                                      (37,'time_38',136,'payload1_1','#c_config_initiator',1)]:
        call=f'P_enc({t}, 1, maxlength(game {g}: {binder}))'
        expected={'call':call,'definitions':count,'game':g,'plaintext_binder':binder,'plaintext_bytes':0,
                  'queries_per_key':1,'signed_coefficient':'2 * '+port,'time':t,'upper':'0'}
        if rows[str(i)]!=expected or '2 * '+port+' * '+call not in signed['bit_secrecy']:
            raise ValueError('empty handshake privacy changes a signed coefficient or plaintext domain')
    if (a['unpriced_original_weight']!=parent['example']['empty_estimate']['missing_coefficient']
            or a['unpriced_original_active']!=35 or a['unpriced_remaining_active']!=33
            or a['unpriced_removed_weights']!=[4,6] or a['unpriced_remaining_weight']!=104
            or a['original_guarded_intercept']!=parent['example']['empty_estimate']['guarded_intercept']
            or a['refined_guarded_intercept']!=a['original_guarded_intercept']
            or a['unpriced_guarded_upper'] is not None or a['unpriced_original_upper'] is not None
            or a['private_traffic_slots_still_unpriced']!=[34,35] or len(a['binding_controls'])!=4):
        raise ValueError('empty handshake privacy misprices the remaining packet terms')
    return {'proof_sha256':RECEIPTS[EMPTY_HANDSHAKE_PRIVACY],'selected_game_sha256':x['selected_game_sha256'],
            'proved_leaf_upper':{i:r['upper'] for i,r in rows.items()},'unpriced_remaining_weight':a['unpriced_remaining_weight'],
            'unpriced_remaining_active':a['unpriced_remaining_active'],'scope':scope}


def selected_packet_primitive_certificates(evidence):
    x=evidence[PACKET_PRIMITIVE_CERTIFICATES]
    b=evidence[PACKET_BLIND_WORK]
    e=evidence[PACKET_EXPOSED_TESTER_WORK]
    f=evidence[PACKET_RESOURCE_FRONTIER]
    example=x['example']
    scope=x['scope']
    parents=(PACKET_BLIND_WORK,PACKET_EXPOSED_TESTER_WORK,PACKET_EXPOSED_INTEGRITY,PACKET_RESOURCE_FRONTIER,
             PACKET_UNIFORM_SIZE_GUARD,PACKET_MATH,PACKET_RISK)
    if (x['schema']!='packet-primitive-certificates-v1' or x['parents_sha256']!={p:RECEIPTS[p] for p in parents}
            or x['selected_game_sha256']!=e['selected_game_sha256'] or x['selected_game_sha256']!=f['selected_game_sha256']
            or x['strict']['tools_sha256']!=e['tools_sha256'] or x['strict']['signed_obligations']!=135
            or x['strict']['joined_obligations']!=5 or len(x['strict']['mutations'])!=3
            or scope['signed_terms']!=45 or scope['indexed_original_leaves']!=38 or scope['computational_middle_terms']!=1
            or scope['guard']!='common_source_size_guard' or scope['two_orientations_per_claim'] is not True
            or scope['charges_first_refusals_once'] is not True or scope['assumptions_and_deployment_established'] is not False
            or scope['real_primitive_advantage_estimates'] is not None or scope['deployment_rates'] is not None):
        raise ValueError('packet primitive certificates lose a signed assumption or supply a deployment advantage')
    erows=e['worked']['source_sized']['rows']; brows=b['worked']['rows']
    actual = [[r['leaf'], r['coefficient'], r['through_queries']] for r in example['nine']]
    wanted = [[r['leaf'], r['weight'], r['decryption_cap']] for r in brows]
    wanted.extend([r['leaf'], r['weight'], r['full_block_query_cap']] for r in erows)
    complete=example['complete_example']
    if (actual!=wanted or scope['blind_integrity_leaves']!=[r['leaf'] for r in brows]
            or scope['exposed_integrity_leaves']!=[r['leaf'] for r in erows]
            or example['empty_estimate']['missing_coefficient']!=114 or example['nine_only']['missing_coefficient']!=84
            or len(example['controls'])<19 or complete['assigned_leaf_count']!=38 or complete['guarded_allowance']!=0
            or complete['original_cut_bounds']!=['1/8','1/16'] or complete['original_guess_upper']!='19/32'
            or complete['original_allowance']!=196608 or complete['unguarded_before_cut_evidence'] is not None):
        raise ValueError('packet primitive certificates change a query envelope, residual or first-refusal charge')
    return {'proof_sha256':RECEIPTS[PACKET_PRIMITIVE_CERTIFICATES],'selected_game_sha256':x['selected_game_sha256'],
            'nine_resource_envelopes':actual,'residual_example':example['empty_estimate'],'scope':scope}


def selected_packet_exposed_tester_work(evidence):
    x=evidence[PACKET_EXPOSED_TESTER_WORK]
    parent=evidence[PACKET_EXPOSED_INTEGRITY]
    guard=evidence[PACKET_UNIFORM_SIZE_GUARD]
    worked=x['worked']
    source=worked['source_sized']
    scope=x['scope']
    if (x['schema']!='packet-exposed-tester-work-v1' or x['selected_game_sha256']!=parent['selected_game_sha256']
            or guard['selected_game_sha256']!=x['selected_game_sha256'] or x['tools_sha256']!=parent['tools_sha256']
            or x['parents_sha256']!={p:RECEIPTS[p] for p in (PACKET_BLIND_INTEGRITY,PACKET_EXPOSED_INTEGRITY,PACKET_UNIFORM_SIZE_GUARD)}
            or x['strict_verus_obligations']!=131 or len(x['verus_controls'])!=6
            or scope['per_key_encryption_cap']!=1 or scope['full_block_bytes']!=64
            or not all(scope[k] is True for k in ('one_table_for_auth_and_payload','first_hit_stops','exact_replay_returns_saved_plaintext'))
            or any(scope[k] is not None for k in ('timing_rate_certificate','deployment_workload_or_primitive_advantages'))):
        raise ValueError('exposed tester work changes the primitive or credits missing deployment assumptions')
    for mode in ('source_sized','provider_sized'):
        leaf=worked[mode]
        if (leaf['game_sha256']!=x['selected_game_sha256'] or leaf['mode']!=mode or len(leaf['rows'])!=4
                or leaf['full_block_advantages'] is not None or leaf['deployment_rates'] is not None):
            raise ValueError('exposed tester work drops a signed leaf or supplies primitive rates')
        for row,original in zip(leaf['rows'],parent['worked']['rows']):
            if ([row['leaf'],row['weight'],row['opens'],row['full_block_query_cap'],row['signed_time']]
                    !=[original['leaf'],original['weight'],original['dec'],original[mode]['block_query_upper'],
                       {'argument':original['time'],'kind':'time','upper':None}]
                    or row['bounds']['zero']+row['bounds']['stream']!=row['full_block_query_cap']
                    or row['branches']['novel']['replay_return']!=0 or row['branches']['replay']['mac']!=0):
                raise ValueError('exposed tester work changes a time argument or confuses replay with authentication')
    if (source['weighted_coordinate_caps']!={'fixed':18,'turn':66,'seal':18,'open':30,'zero':48,'stream':4872,'xor':311404,
             'mac':39048,'auth_bytes':623832,'compare_tag':30,'lookup_bytes':312948,'seal_return':311692,'replay_return':311404}
            or worked['illustrative_combined_signed_times']['source_time']!=[202,203,205,201]
            or [r['total_upper'] for r in worked['illustrative_combined_signed_times']['per_leaf']]!=['2256','7887','211','213']
            or x['fixtures']['rfc8439']['published_tag_hex']!='1ae10b594f09e26a7e902ecbd0600691'
            or x['fixtures']['rfc8439']['first_hit']['turns']!=1):
        raise ValueError('exposed tester work changes a source-sized count or continues after success')
    return {'proof_sha256':RECEIPTS[PACKET_EXPOSED_TESTER_WORK],'selected_game_sha256':x['selected_game_sha256'],
            'work_scope_sha256':source['work_scope_sha256'],'per_leaf_block_caps':[row['full_block_query_cap'] for row in source['rows']],
            'weighted_coordinate_caps':source['weighted_coordinate_caps'],'scope':scope}


def selected_packet_uniform_size_guard(evidence):
    x=evidence[PACKET_UNIFORM_SIZE_GUARD]
    exposed=evidence[PACKET_EXPOSED_INTEGRITY]
    src=evidence[LENGTH_DUMMY]
    b=evidence[PACKET_BLIND_WORK]
    sizes=x['ranges']
    sc=x['scope']
    rows=exposed['worked']['rows']
    expected={'request_send':[9,16401],'response_send':[10,61450],'request_open':[25,16417],
              'response_open':[26,61466],'first_payload':[16,16],'second_payload':[16,16]}
    if (x['schema']!='packet-uniform-size-guard-v1'
            or x['parents_sha256']!={p:RECEIPTS[p] for p in (PACKET_EXPOSED_INTEGRITY,PACKET_BLIND_WORK,LENGTH_DUMMY)}
            or x['selected_game_sha256']!=exposed['selected_game_sha256'] or x['selected_game_sha256']!=b['selected_game_sha256']
            or x['selected_game_sha256']!=src['packet']['game_sha256'] or x['tools_sha256']!=exposed['tools_sha256']
            or x['strict']!={'gate':73,'source':237} or len(x['verus_controls'])!=7
            or sc['guard_is_common_and_online'] is not True or sc['reads_payload_contents_for_gate'] is not False
            or sc['original_ineligible_refusals_preserved'] is not True or sc['one_refusal_charge_per_original_execution'] is not True
            or sc['source_association_is_per_wire'] is not True or sc['one_middle_packet_term'] is not True
            or any(sc[k] is not None for k in ('arbitrary_original_cut_masses','deployment_workload_or_advantage','caller_runtime_and_original_block_advantages'))):
        raise ValueError('uniform packet size guard changes the program or credits unknown first-cut mass')
    if (sizes!=expected or x['verified_intermediate_games']!=[78,85,90,114]
            or [row['source_sized']['plaintext_max'] for row in rows]!=[sizes['request_send'][1],sizes['response_send'][1],0,0]
            or [row['source_sized']['candidate_wire_max'] for row in rows]!=[sizes['request_open'][1],sizes['response_open'][1],16,16]
            or x['source_envelope']!=exposed['worked']['totals']['source_sized']
            or x['fixture']['ordinary_registered_sends']!=[['c_N_init_send_config',17,False],['c_N_resp_send_config',10,False]]
            or [[x['fixture']['tight'][arm][k] for k in ('total','ordinary_votes','guard_votes','first_cut')] for arm in ('false','true')]
               !=[[9,0,0,0],[9,5,0,5]]):
        raise ValueError('uniform packet size guard changes the six channels or omits the original first refusal')
    return {'proof_sha256':RECEIPTS[PACKET_UNIFORM_SIZE_GUARD], 'exposed_integrity_sha256':RECEIPTS[PACKET_EXPOSED_INTEGRITY],
            'selected_game_sha256':x['selected_game_sha256'], 'ranges':sizes, 'source_envelope':x['source_envelope'],'scope':sc}


def selected_packet_exposed_integrity(evidence):
    x = evidence[PACKET_EXPOSED_INTEGRITY]
    blind = evidence[PACKET_BLIND_INTEGRITY]
    scope = x['scope']
    rows = x['worked']['rows']
    parents = (PACKET_BLIND_INTEGRITY, PACKET_BLIND_WORK, PACKET_RESOURCE_FRONTIER)
    if (x['schema'] != 'packet-exposed-integrity-v1' or x['parents_sha256'] != {p:RECEIPTS[p] for p in parents}
            or x['selected_game_sha256'] != blind['selected_game_sha256']
            or x['tools_sha256'] != blind['tools_sha256']
            or scope['encryption_queries_per_local_key'] != 1 or scope['middle_packet_terms'] != 1
            or scope['joint_block_distinguisher_advantages'] is not None or scope['production_advantage'] is not None
            or scope['deployment_time'] is not None or scope['source_caps_in_all_hybrids_required'] is not True
            or scope['provider_encoding_and_supported_encryptions_required'] is not True
            or x['source_domain']['checked_clamp']['support'] != 2**106 or x['source_domain']['checked_clamp']['preimages_each'] != 2**22
            or x['source_domain']['provider_member_sha256'] != blind['source_domain']['provider_crates']['chacha20poly1305']['member_sha256']
            or x['source_domain']['provider_max_body'] != 64*(2**32-1)-1 or x['hol']['p'] != 2**130-5
            or x['hol']['tag_modulus'] != 2**128 or 'POLY1305_PUBLIC_FIBRES' not in x['hol']['article_theorems']
            or x['verus_obligations'] < 95 or len(x['verus_controls']) != 6 or x['hol_control'] != 'seven_lifts'):
        raise ValueError('exposed packet integrity changes the block game, checked root counts or domain')
    totals = x['worked']['totals']
    if ([r['leaf'] for r in rows] != [19,21,22,30] or [r['weight'] for r in rows] != [4,4,4,6]
            or [r['enc'] for r in rows] != [1,1,1,1] or [r['dec'] for r in rows] != [1,1,1,3]
            or [r['source_sized']['degree'] for r in rows] != [1027,3842,3,3]
            or [r['source_sized']['block_query_upper'] for r in rows] != [259,963,2,4]
            or [x['cv_bindings'][str(r['leaf'])]['game'] for r in rows] != [78,85,90,114]
            or totals['source_sized']['weighted_ideal_units'] != 156336
            or totals['provider_sized']['weighted_ideal_units'] != 4123168603792
            or any(t['denominator'] != 2**106 for t in totals.values())
            or any(sum(r['weight']*r[mode]['ideal_units'] for r in rows) != v['weighted_ideal_units'] for mode,v in totals.items())):
        raise ValueError('exposed packet integrity changes a signed leaf or its weighted domain')
    return {'proof_sha256':RECEIPTS[PACKET_EXPOSED_INTEGRITY], 'selected_game_sha256':x['selected_game_sha256'],
            'worked':x['worked'], 'scope':scope}


def selected_packet_blind_work(evidence):
    x=evidence[PACKET_BLIND_WORK]
    blind=evidence[PACKET_BLIND_INTEGRITY]
    meter=evidence[PACKET_SCHEDULER_RESOURCES]
    scope=x['scope']
    rows=x['worked']['rows']
    if (x['schema']!='packet-blind-work-v1'
            or x['parents_sha256']!={p:RECEIPTS[p] for p in (PACKET_BLIND_INTEGRITY,PACKET_SCHEDULER_RESOURCES,PACKET_ENVIRONMENT)}
            or x['selected_game_sha256']!=blind['selected_game_sha256'] or x['selected_game_sha256']!=meter['game_sha256']
            or x['tools_sha256']!=blind['tools_sha256'] or x['tools_sha256']!=evidence[PACKET_ENVIRONMENT]['tools_sha256']
            or x['strict']!={'signed_tester_and_guard': 142, 'source_scheduler': 235} or scope['public_frame_header_included'] is not False
            or scope['middle_packet_terms']!=1 or scope['reported_elapsed_time'] is not None
            or scope['deployed_workload_or_security_advantage'] is not None
            or scope['original_alias_time_and_certified_rate_units_required'] is not True
            or scope['public_domain']!='guarded original dispatch or a proved all-hybrids size-conforming program'
            or scope['native_receiver_caps']!={'first_payload':16,'second_payload':16,'request_wire':16417,'response_wire':61466}
            or set(x['semantic_controls'])!={'shrink_reached_response_cap','advance_oversized_call','omit_authenticated_length_block','skip_response_framing'}):
        raise ValueError('blind packet work changes the public program, source receiver or time domain')
    ids=[0,23,24,25,26]
    if ([r['leaf'] for r in rows]!=ids
            or [[r['leaf'],r['weight'],r['decryption_cap'],r['max_ad_bytes']] for r in rows]!=blind['worked']['leaf_coefficient_queries_ad_bytes']
            or [r['public_input'] for r in rows]!=['c_init2resp_recv','c_resp2init_recv','c_N_init_recv','c_resp2init_recv','c_N_init_recv']
            or [r['max_received_bytes'] for r in rows]!=[16,16,61466,16,61466]
            or [r['max_reduction_work']['mac_blocks'] for r in rows]!=[12,3,3842,3,3842]
            or [len(x['cv_bindings'][str(i)]['all_typed_bindings']) for i in ids]!=[1,1,2,1,3]
            or any(x['cv_bindings'][str(r['leaf'])]['port']!=r['public_input'] for r in rows)
            or x['worked']['weighted_reduction_work']!={'fixed':12,'observer_resumes_and_length_checks':24,
                'block_zero_calls':24,'mac_blocks':15428,'full_tag_comparisons':24,
                'candidate_wire_bytes':246184,'associated_data_bytes':640}
            or x['source_fixture']['ordinary_backend_argument_lengths']['complete']!=[
                ['c_init2resp_recv',16],['c_init2resp_recv',16],['c_resp2init_recv',16],
                ['c_N_resp_recv',33],['c_N_init_recv',26]]):
        raise ValueError('blind packet work changes the selected intermediate binders or work envelope')
    return {'proof_sha256':RECEIPTS[PACKET_BLIND_WORK],'blind_integrity_sha256':RECEIPTS[PACKET_BLIND_INTEGRITY],
            'selected_game_sha256':x['selected_game_sha256'],'worked':x['worked'],'scope':scope}


def selected_packet_blind_integrity(evidence):
    from fractions import Fraction
    x = evidence[PACKET_BLIND_INTEGRITY]
    parent = evidence[PACKET_RESOURCE_FRONTIER]
    traffic = evidence[DUPLEX_TRAFFIC_KEYS]
    scope = x['scope']
    worked = x['worked']
    source = x['source_domain']
    known = Fraction(354,2**251) + Fraction(6,2**256)
    tag = Fraction(24,2**128)
    if (x['schema'] != 'packet-blind-integrity-v1'
            or x['parents_sha256'] != {p:RECEIPTS[p] for p in (PACKET_RESOURCE_FRONTIER,DUPLEX_TRAFFIC_KEYS,COMPLETE_OPEN)}
            or x['selected_game_sha256'] != parent['selected_game_sha256']
            or x['tools_sha256'] != parent['tools_sha256'] or x['strict_verus_obligations'] != 71
            or any(x['tools_sha256'][k]!=traffic['tools_sha256'][k] for k in x['tools_sha256'])
            or x['primitive'] != 'ChaCha20-IETF-20-rounds/block-counter-0/first-32-bytes/256-bit-uniform-key/96-bit-nonce-RF'
            or source['input_files']['proof/duplex-traffic-keys/traffic.rs'] != traffic['inputs_sha256']['proof/duplex-traffic-keys/traffic.rs']
            or source['primitive_library_sha256'] != '3d296561d972b20cf443ca4acc2280e4c19f558f8233cd204cec47a915a5df94'
            or evidence[COMPLETE_OPEN]['scope']['public_machine'] != 'CANDIDATE_SNOW_OPEN_PUBLIC'
            or set(x['semantic_controls']) != {'truncate_uniform_pad','free_last_guess','discard_later_acceptance',
                'erase_computational_cost','read_multiplier_as_pad','drop_ad_mac_section','reverse_nonce_high_words','drop_high_radix_digit'}):
        raise ValueError('blind packet integrity selects a different primitive, process or proof')
    if (any(type(scope[k]) is not int or scope[k]!=v for k,v in
                {'encrypt_queries':0,'tag_bits':128,'nonce_bits':96,'uniform_key_bits':256,'block_counter':0,'block_bytes_used':32}.items())
            or scope['key_corruption'] is not False or scope['adaptive_repeated_nonce_and_early_stop'] is not True
            or scope['block_zero_prf_advantage'] is not None or scope['deployment_laws_and_time_costs'] is not None
            or scope['exact_transport_join']!='first nonce zero, empty AD, original numeric open'
            or scope['source_method_cross_prover'] is not True
            or worked['leaf_coefficient_queries_ad_bytes'] != [[0,4,4,32],[23,2,1,32],[24,2,1,0],[25,2,1,32],[26,2,1,0]]
            or worked['tag_units']!=24 or worked['tag_denominator']!=2**128
            or worked['block_zero_coefficient']!=12 or worked['encryption_exposed_coefficient']!=18
            or worked['remaining_original_coefficient']!=102
            or worked['encryption_exposed_coefficient']+worked['block_zero_coefficient']!=parent['worked']['metered_traffic']['primitive_coefficients']['P_encctxt']
            or Fraction(worked['weighted_ideal_upper'])!=tag or Fraction(worked['conditional_subtotal'])!=known+tag
            or Fraction(worked['remaining_strict_sum_for_example_target'])!=Fraction(1,2**20)-known-tag
            or worked['illustrative_max64_mac_blocks']!=[24,6,4,6,4]
            or x['finite']['same_nonce']!='1/2' or x['rfc8439']['tester']!=[True,2,1,10]):
        raise ValueError('blind packet integrity differs from the stopped query domain or weighted estimate')
    return {'proof_sha256':RECEIPTS[PACKET_BLIND_INTEGRITY],'parent_sha256':RECEIPTS[PACKET_RESOURCE_FRONTIER],
            'selected_game_sha256':x['selected_game_sha256'],'primitive':x['primitive'],'worked':worked,'scope':scope}


def selected_packet_resource_frontier(evidence):
    from fractions import Fraction
    result = evidence[PACKET_RESOURCE_FRONTIER]
    app = evidence[ISSUER_PACKET_APPLICATION]
    resources = (PACKET_RUNTIME, HASH_CARRIER, PACKET_SCHEDULER_RESOURCES)
    scope = result['scope']
    if (result['schema'] != 'packet-resource-frontier-v1'
            or result['parents_sha256'] != {p: RECEIPTS[p] for p in (ISSUER_PACKET_APPLICATION, *resources)}
            or result['application_sha256'] != RECEIPTS[ISSUER_PACKET_APPLICATION]
            or result['selected_game_sha256'] != app['selected_game_sha256']
            or any(result['selected_game_sha256'] != evidence[p]['game_sha256'] for p in resources)
            or result['tools_sha256'] != app['tools_sha256']
            or result['strict_prerequisites'] != app['strict_prerequisites']
            or result['strict_query_driver'] != app['strict_query_driver'] or result['strict_join'] != 878
            or set(result['semantic_controls']) != {'ignore_dummy_positive_support', 'discard_distinct_call_repetitions',
                'treat_next_ticket_as_free', 'allow_unscaled_application_goal'}
            or set(result['input_controls']) != {'missing_dummy_mass','boolean_weight','result_in_place_of_forward',
                'coercive_leaf_id','swapped_primitive_certificates','different_resource_domain','unknown_game_length'}):
        raise ValueError('packet resource frontier selects different application, game, or checked arithmetic')
    if (scope['original_port_counts'] != 7 or scope['replication_counts'] != 3 or scope['signed_probability_calls'] != 38
            or scope['outer_terms'] != 45 or scope['time_aliases'] != evidence[PACKET_RUNTIME]['alias_count']
            or type(scope['middle_terms']) is not int or scope['middle_terms'] != 1
            or scope['positive_game_support_or_proved_caps'] is not True
            or scope['production_primitive_estimates'] is not None or scope['deployed_complete_laws'] is not None
            or scope['deployed_time_and_size_caps'] is not None
            or scope['signed_orientations'] != ['ordinary','complement']
            or scope['required_primitive_families'] != ['P_enc','P_encctxt','P_hash','Pprf','pPRF_ODH']
            or scope['known_game_values'] != ['Pcoll1rand=2^-251','Pcoll2rand=2^-251','1/|hashoutput_t|=2^-256']):
        raise ValueError('packet resource frontier changes the signed or deployment domain')
    m, c = result['worked']['metered_traffic'], result['worked']['original_packet_driver']
    known = Fraction(354, 2**251) + Fraction(6, 2**256)
    if (m['native_counts'] != [1,1,1,1,3,2,1] or m['failed_finish_counts'] != [0,0,0,0,3,2,1]
            or m['primitive_coefficients'] != {'Pcoll1rand':338,'Pcoll2rand':16,'1/|hashoutput_t|':6,
                'P_encctxt':30,'Pprf':26,'P_hash':28,'pPRF_ODH':12,'P_enc':18}
            or m['unresolved'] != 114 or Fraction(m['known_upper_subtotal']) != known
            or Fraction(m['each_unknown_strict_upper']) != (Fraction(1,2**20)-known)/114
            or m['split_prf_example'] != '1/500'
            or c['weight'] != 768 or c['votes'] != [512,256] or c['counts'] != [0]*7 + [1,1,1]
            or c['unknown_hash_coefficient'] != 28 or c['each_hash_strict_upper'] != '257/21504'
            or c['illustrative_filled_allowance'] != 256 or c['illustrative_guess_bound'] != '2/3'):
        raise ValueError('packet resource frontier differs from exact worked counts or strict risk thresholds')
    return {'proof_sha256': RECEIPTS[PACKET_RESOURCE_FRONTIER], 'application_sha256': result['application_sha256'],
            'selected_game_sha256': result['selected_game_sha256'], 'worked': result['worked'], 'scope': scope}


def selected_issuer_packet_application(evidence):
    result = evidence[ISSUER_PACKET_APPLICATION]
    issuer, branch, packet = (evidence[p] for p in (STOPPED_ISSUER_HANDOFF, BRANCHING_PREFIX_RESERVATION, MIDDLE_PACKET))
    parents = {p: RECEIPTS[p] for p in (STOPPED_ISSUER_HANDOFF, BRANCHING_PREFIX_RESERVATION, MIDDLE_PACKET)}
    if (result['schema'] != 'issuer-packet-application-bound-v1' or result['parents_sha256'] != parents
            or result['strict_join'] != 858
            or result['strict_query_driver'] != issuer['strict_query_driver']
            or packet['strict_query_driver'] != 43 or result['strict_query_driver'] != 53
            or result['strict_prerequisites'] != issuer['strict_prerequisites']
            or result['strict_prerequisites'] != packet['strict_addressed_prerequisites']
            or result['strict_prerequisites'] != branch['strict_addressed_prerequisites']
            or any(result['tools_sha256'] != upstream['tools_sha256'] for upstream in (issuer, branch, packet))
            or result['selected_game_sha256'] != issuer['selected_game_sha256']
            or result['selected_game_sha256'] != packet['selected_game_sha256']
            or set(result['semantic_controls']) != {'ignore_world_binding', 'reset_live_observer_history',
                 'discard_acquired_state', 'unconditional_branch_credit', 'omit_right_normalization',
                 'drop_middle_epsilon', 'expose_challenger_to_issuer_label', 'waive_signed_packet_certificate'}):
        raise ValueError('issuer packet application uses a different source observer, branching bound or packet experiment')
    scope = result['scope']
    if (type(scope['active_populations']) is not int or scope['active_populations'] != 2
            or type(scope['constructed_reference_populations']) is not int or scope['constructed_reference_populations'] != 2
            or type(scope['packet_middle_terms']) is not int or scope['packet_middle_terms'] != 1
            or scope['fair_guess_denominator'] != '2*A*B*W' or scope['common_baseline'] != 'A*B*W'
            or scope['excess'] != 'B*dL + A*B*(left.limit + original packet epsilon + right.limit) + A*dR'
            or scope['modes_per_arm'] != ['Exact', 'BeforeSuffix', 'Branching']
            or scope['stopping'] != 'one fixed public seed, rule, emitter, handoff decision, history feed and final test'
            or scope['positive_finite_source_laws_required'] is not True or scope['cv_assignments_instantiated'] is not False
            or scope['deployed_joint_laws'] is not None or scope['aws_grant'] is not None
            or result['theorems'] != ['issuer_trial_lift::Arm::represented','issuer_trial_lift::Arm::transfer',
                 'issuer_acquisition_labels::from_reached','issuer_packet_application::complete','issuer_packet_instance::complete']):
        raise ValueError('issuer packet application differs on stopped laws, common denominator or deployment scope')
    return {'proof_sha256': RECEIPTS[ISSUER_PACKET_APPLICATION], 'parents_sha256': parents,
            'selected_game_sha256': result['selected_game_sha256'], 'scope': scope}


def selected_stopped_issuer_handoff(evidence):
    result = evidence[STOPPED_ISSUER_HANDOFF]
    sampler, observer = evidence[CAUSAL_ISSUER_SAMPLER], evidence[STOPPED_PUBLIC_OBSERVER]
    fixtures = evidence[ISSUANCE_REFINEMENT]
    parents = {p: RECEIPTS[p] for p in (CAUSAL_ISSUER_SAMPLER, STOPPED_PUBLIC_OBSERVER)}
    shared = ('joint_environment.rs', 'stopped_public_observer.rs', 'stopped_public_observer_law.rs')
    for name in shared:
        path = 'proof/ideal-attestation/' + name
        if result['inputs_sha256'][path] != observer['inputs_sha256'][path]:
            raise ValueError('stopped issuer handoff binds different source observer')
    for name in shared[1:]:
        if result['staged_sha256'][name] != observer['staged_sources_sha256']['proof/ideal-attestation/' + name]:
            raise ValueError('stopped issuer handoff staged different stopping semantics')
    if (result['parents_sha256'] != parents
            or result['tools_sha256'] != sampler['tools_sha256']
            or result['tools_sha256'] != observer['tools_sha256']
            or result['strict_prerequisites'] != sampler['strict_prerequisites']
            or result['strict_query_driver'] != sampler['strict_query_driver']
            or result['selected_game_sha256'] != sampler['selected_game_sha256']
            or result['selected_game_sha256'] != fixtures['selected_game_sha256']
            or result['strict_join'] != 738 or result['acquisition_fixtures'] != fixtures['public_fixtures']):
        raise ValueError('stopped issuer handoff uses a different issuer, source acquisition, or application experiment')
    identities, cases, scope = result['identities'], result['finite_cases'], result['scope']
    if (identities != {
                'actual': 'claims + responses - issuer_erased + setup + continuation - boundary_erased',
                'before_suffix': 'claims + responses - issuer_erased + setup + protected',
                'fair_guess_denominator': '2 * left_weight * right_weight',
                'normalization': 'left_weight * right_weight'}
            or set(result['controls']) != {'discard_open_configuration', 'retain_secret_after_stop',
                 'replace_retained_packet_words', 'reset_final_provider_state', 'remove_issuer_rebate',
                 'weaken_open_tie_check'}
            or scope['aws_authorization'] is not None or scope['deployment_joint_laws'] is not None
            or scope['wall_clock_leakage'] is not None or scope['pre_stop_state_revealed'] is not False
            or scope['handoff_domain'] != 'nonempty Ready prefix at Limit or Policy'):
        raise ValueError('stopped issuer handoff changes the conditional accounting or platform scope')
    if len(cases) != 10:
        raise ValueError('stopped issuer handoff has a different finite observation family')
    for row in cases.values():
        if (row['actual'] != row['claims'] + row['responses'] - row['issuer_erased']
                    + row['setup'] + row['continuation'] - row['boundary_erased']
                or row['prefix_upper'] != row['claims'] + row['responses'] - row['issuer_erased']
                    + row['setup'] + row['protected']
                or not 0 <= row['actual'] <= row['prefix_upper'] <= row['denominator']):
            raise ValueError('stopped issuer handoff fixture breaks exact joint accounting')
    def counts(k, *fields):
        return tuple(cases[k][f] for f in fields)
    if (counts('same_logs_different_sealed_state', 'claims', 'responses', 'protected', 'actual') != (0,0,6,6)
            or counts('hidden_state_never_signalled', 'protected', 'actual') != (6,0)
            or counts('explicit_terminal_erases_residual', 'protected', 'actual') != (0,0)
            or counts('immediate_stop', 'protected', 'actual') != (0,0)
            or counts('inside_authorization', 'responses', 'issuer_erased', 'actual') != (6,6,0)
            or counts('no_query_terminal_or_policy', 'claims', 'responses', 'setup', 'actual') != (0,0,2,2)
            or counts('checkpoint_without_phase_tag', 'setup', 'boundary_erased', 'actual') != (6,6,0)
            or counts('seed_correlated_with_residual', 'protected', 'actual') != (4,4)
            or counts('one_sided_open_fibres', 'denominator', 'protected', 'actual') != (144,0,72)
            or counts('empty_support', 'denominator', 'actual') != (0,0)):
        raise ValueError('stopped issuer handoff changes a stopped, hidden or correlated witness')
    return {'proof_sha256': RECEIPTS[STOPPED_ISSUER_HANDOFF], 'parents_sha256': parents,
            'finite_accounting': identities, 'scope': scope}


def selected_online_application_prefix_driver(evidence):
    item = evidence[ONLINE_APPLICATION_PREFIX_DRIVER]
    branch = evidence[BRANCHING_PREFIX_RESERVATION]
    peer = evidence[PAIRED_RECEIPT_POLICY_LAW]
    scope = item['scope']
    if (item['schema'] != 'online-application-prefix-driver-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in (BRANCHING_PREFIX_RESERVATION, PAIRED_RECEIPT_POLICY_LAW)}
            or not item['tools_sha256'] == branch['tools_sha256'] == peer['tools_sha256']
            or item['native_client_sha256'] != peer['native_client_sha256']
            or item['runner_sha256'] != peer['runner_sha256'] or item['measured_streams_sha256'] != peer['measured_streams_sha256']
            or branch['scope']['prefix_residual'] != 'prefix_application::lost'
            or (scope['exec'],scope['one_step'],scope['law'],scope['complete_counts'],scope['u32_entropy']) !=
                ('online_prefix::run','online_prefix::Cursor::advance','online_law::stopped_law','stopped_public_law::yes','online_entropy::fixed_word')
            or scope['u32_entry'] != 'online_entropy::sample_and_run'
            or scope['uniform_rank_independent_of_tapes'] is not True or scope['local_integer_cells_required'] is not True
            or (scope['initial_draws'],scope['bits_per_activation'], scope['rounding_per_internal_edge']) != (1,1,0)
            or scope['band_comparisons_per_activation'] != 'maximum public row width in bands'
            or scope['u32_rejection_numerator'] != '2^32 mod W' or scope['horizon_is_terminal'] is not False
            or scope['external_rule_cost_included'] is not False or scope['native_elapsed_time_bound'] is not None
            or scope['deployed_kernel_law'] is not None or scope['production_probability'] is not None):
        raise ValueError('online prefix driver differs on the experiment, entropy or cost contract')
    profiles = item['profiles']
    if (set(profiles) != {'max','cortex-a53'} or set(profiles) != set(peer['measured_streams_sha256'])
            or item['edge_cases'] != {'tapes':8,'root':5,'exhausted':2,'terminal':3,'short_horizon':3,'invalid_row':'invalid'}):
        raise ValueError('online prefix driver differs on the available profiles or exhaustion cases')
    for cpu,key in (('max','left_tickets'),('cortex-a53','right_tickets')):
        row = profiles[cpu]
        w = sum(peer['lab_example'][key])
        if (row['weights'] != peer['lab_example'][key] or row['root_tickets'] != w
                or (row['independent_fixed_tapes'], row['checked_executions']) != (3,15*w)
                or (row['u32_copies_per_rank'], row['u32_rejected']) != divmod(2**32,w)
                or row['changed_path_at_fixed_rank'] is not True or row['max_bands_per_row'] != 3
                or row['depth_budget']+1 != peer['lab_example']['stop_limits_checked']
                or row['max_bit_queries'] != row['depth_budget']-1
                or not row['max_bit_queries'] <= row['max_band_comparisons'] <= row['depth_budget']*row['max_bands_per_row']):
            raise ValueError('online prefix driver differs on the tested weights, query counts or root rejection')
    return {'proof_sha256': RECEIPTS[ONLINE_APPLICATION_PREFIX_DRIVER], 'stopped_test': 'stopped_public_law::yes',
            'supported_initial_sampling':'one 32-bit draw with exact rejection',
            'max_queries_per_word':max(row['max_bit_queries'] for row in profiles.values()),
            'local_integer_cells_required':True,'native_elapsed_time_bound':None,'production_probability':None}


def selected_native_conditioned_prefix(name, service, client, evidence):
    item = evidence[NATIVE_CONDITIONED_PREFIX]
    driver = evidence[ONLINE_APPLICATION_PREFIX_DRIVER]
    archive = evidence[NATIVE_RELAY]
    observer = evidence[STOPPED_PUBLIC_OBSERVER]
    images = archive['native_image_sha256']
    m = item['measured']
    scope = item['scope']
    parents = (ONLINE_APPLICATION_PREFIX_DRIVER, NATIVE_RELAY, STOPPED_PUBLIC_OBSERVER)
    roles = {role:{'context':i,'service':role+'/service','client':role+'/client',
                   'service_sha256':images['service_sha256'][role],'client_sha256':images['client_sha256']}
             for i,role in enumerate(('original','framed'))}
    if (item['schema'] != 'native-conditioned-prefix-v1'
            or item['parents_sha256'] != {p:RECEIPTS[p] for p in parents}
            or observer['parents_sha256'][NATIVE_RELAY] != RECEIPTS[NATIVE_RELAY]
            or item['tools_sha256'] != driver['tools_sha256'] or item['original_stage_sha256'] != driver['staged_files_sha256']
            or item['native_images'] != images or item['roles'] != roles or name not in roles
            or roles[name]['service_sha256'] != service or images['client_sha256'] != client
            or scope['theorem'] != 'relay_acquisition::Record::handoff' or scope['origin'] != 'native_posterior::invert'
            or scope['pathwise'] != 'native_conditional::pathwise' or scope['resume'] != 'native_conditional::resume'
            or scope['projection'] != ['kind','phase','source','destination','byte_count']
            or scope['payload_bytes_in_projected_word'] is not False or scope['retains_prior_watch'] is not True
            or scope['conditional_on_same_run_prefix'] is not True or scope['requires_independent_uniform_rank'] is not True
            or scope['assigned_cross_fixture_weights'] is not True or scope['profiles_are_security_game_arms'] is not False
            or scope['terminal_from_archive_exhaustion'] is not False or scope['new_native_acquisitions'] != 0
            or scope['deployment_execution_law'] is not None or scope['production_probability'] is not None):
        raise ValueError('native conditioned prefix differs on paired operators, selected profile, observer, or same-run law')
    ordered = ['honest/max','honest/cortex-a53','model-answer/max']
    full = m['full_token_sha256']
    size = m['length_token_sha256']
    if (m['context_role_order'] != ['original','framed'] or m['cases'] != ordered or m['assigned_weights'] != [1,2,3]
            or m['lengths'] != [156,156,168] or m['all_boundaries'] != 483 or m['histograms'] != 528
            or (m['full_byte_shared_events_short_vs_answer'],m['addressed_length_shared_events_short_vs_answer']) != (0,77)
            or m['next_event'] != {'kind':'read','phase':'request','source':'framed/client','destination':'relay','bytes':[38,51]}
            or (m['root_tickets'],m['after_77'],m['after_78']) != (6,6,{'short':3,'model_answer':3})
            or set(full) != set(ordered) or set(size) != set(ordered)
            or not (full[ordered[0]] == full[ordered[1]] != full[ordered[2]] and size[ordered[0]] == size[ordered[1]] != size[ordered[2]])
            or any(set(m['endpoint_event_counts'][case]) != {'original/client','original/service','framed/client','framed/service'}
                   for case in ordered)):
        raise ValueError('native conditioned prefix differs on the archival full-byte and addressed-length observations')
    for case,cpu,at in (('honest','max',0),('honest','cortex-a53',1),('model-answer','max',2)):
        raw = archive['schedules'][cpu][case]
        if raw['relay_writes']+len(raw['peers'])*5 != m['lengths'][at]:
            raise ValueError('native conditioned prefix differs on the actual recorded read/write groups')
    return {'proof_sha256':RECEIPTS[NATIVE_CONDITIONED_PREFIX], 'selected_service_role':roles[name]['service'],
            'selected_service_sha256':service,'common_client_sha256':client,'paired_image_roles':roles,
            'full_byte_common_events':0,'addressed_length_common_events':77,'same_run_conditional_restart':True,
            'deployment_execution_law':None,'production_probability':None}


def selected_directed_session_wire(name, service, client, evidence):
    item = evidence[DIRECTED_SESSION_WIRE]
    relay = evidence[NATIVE_RELAY]['native_image_sha256']
    scope = item['scope']
    if (item['schema'] != 'directed-session-wire-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in (SESSION_FRAMES, NATIVE_RELAY)}
            or relay['service_sha256'].get(name) != service or relay['client_sha256'] != client
            or any(item['inputs_sha256'][p] != gate.digest(gate.ROOT / p) for p in (
                'tee/release/observe_client_session.py', 'tee/release/qualify_client_session.py',
                'proof/client-session-frames/session_frames.py'))):
        raise ValueError('directed session wire selects different archive or endpoint sources')
    complete = item['synthetic_seven_frames']
    native = item['native_fixture_suffixes']
    required = {f'{case}/{cpu}/{role}' for role in ('original','framed')
                for case,cpu in (('honest','max'),('honest','cortex-a53'),('model-answer','max'))}
    if (set(native) != required or scope != {
            'v2_frames':7,'generic_source_directional_streams':2,'native_post_approval_frames_each':5,
            'native_sessions':6,'actual_challenge_offer_approval_observed_here':False,
            'source_journal_success_required':True,'certifies_syscall_timing_or_write_cuts':False,
            'remote_service_receipt_consumption_proved':False,'uniform_deployment_law':False}
            or complete['production_collector_then_replay'] is not True
            or complete['v1_reports_complete_word'] is not False or complete['real_offer_approval'] is not False
            or complete['distinct_v2_share_v1_projection'] is not True):
        raise ValueError('directed session wire changes its archive evidence scope')
    selected = native[f'model-answer/max/{name}']
    if (selected['phase_payload_lengths'] != [48,48,47,36,32]
            or [x['bytes'] for x in selected['directed_suffixes']] != [139,92]
            or complete['payload_lengths'] != [32,177,48,48,47,36,32]):
        raise ValueError('directed session wire changes selected native suffix or lengths')
    return {'proof_sha256':RECEIPTS[DIRECTED_SESSION_WIRE],
            'successful_archive_frames':7,'legacy_complete_wire_reconstructable':False,
            'native_post_approval_frames':5,'model_answer_max_directed_suffixes':selected['directed_suffixes'],
            'live_approval_observed_in_article':False,'syscall_timing_and_write_cuts_proved':False}


def selected_observed_full_byte_driver(name, service, client, evidence):
    item = evidence[OBSERVED_FULL_BYTE_DRIVER]
    shared = evidence[SHARED_ONLINE_APPLICATION_DRIVER]
    captured = evidence[NATIVE_CONDITIONED_PREFIX]
    relay = evidence[NATIVE_RELAY]
    roles = captured['roles']
    scope = item['scope']
    stats = item['native_vectors']
    if (item['schema'] != 'observed-full-byte-driver-v1' or item['parents_sha256'] !=
            {p:RECEIPTS[p] for p in (SHARED_ONLINE_APPLICATION_DRIVER,NATIVE_CONDITIONED_PREFIX)}
            or not item['native_images'] == captured['native_images'] == relay['native_image_sha256']
            or item['native_image_roles'] != roles or roles[name]['service_sha256'] != service or roles[name]['client_sha256'] != client
            or item['tools_sha256'] != shared['tools_sha256']
            or item['strict_prerequisites'] != shared['strict_prerequisites'] or item['strict_query_driver'] != shared['strict_query_driver']
            or scope['theorem'] != 'literal_application::complete' or scope['executable'] != 'literal_decoder::observe'
            or scope['first_error'] != 'literal_observation::first'
            or scope['literal_fields'] != ['kind','phase','source','destination','all payload bytes','terminal flag']
            or scope['required_correspondence'] != 'same positive source row produces the projected native word'
            or (scope['additional_per_arm_numerator'],scope['per_arm_denominator'],scope['direct_additional_numerator'],scope['middle_terms']) !=
                ('2*W*N*E','2*A*W*N','W*(B*EL+A*ER)',1)
            or scope['native_wire_confidentiality_assumed'] is not False or scope['common_public_decoder'] is not True
            or scope['external_adaptive_feedback_requires_realization'] is not True or scope['profiles_are_security_arms'] is not False
            or scope['production_probability'] is not None or scope['native_universal_row_law'] is not None):
        raise ValueError('full-byte observer differs on the selected service, shared decoder, source correspondence or residual costs')
    base = captured['measured']
    if ((stats['case_names'],stats['weights'],stats['complete_events']) != (base['cases'],base['assigned_weights'],base['lengths'])
            or (stats['common_length_events'],stats['common_full_events']) !=
                (base['addressed_length_shared_events_short_vs_answer'],base['full_byte_shared_events_short_vs_answer'])
            or stats['first_frame_byte_offset'] != 4 or len(set(stats['first_frame_bytes'])) != 2
            or stats['fixed_tapes_per_case'] != 2 or stats['initializer_rejection_checks'] != 22):
        raise ValueError('full-byte observer differs on the recorded length and literal views')
    cases = stats['cases']
    if (cases['immediate']['first_bad'] != [] or cases['all']['missing'] != 3
            or any((cases[k]['first_bad'],cases[k]['full_vote_gap']) != ([[0,3]],3)
                   for k in ('first_only','before_fork','all','stop_on_short_byte','stop_on_model_byte'))
            or any(cases[k]['missing'] != 3 for k in ('independent_short_length_future','independent_model_length_future'))
            or any((cases[k]['total'],cases[k]['first_bad'],cases[k]['full_vote_gap'],cases[k]['missing']) != (3,[],0,0)
                   for k in ('conditional_short','conditional_model'))):
        raise ValueError('full-byte observer differs on active first errors, conditional fibers or the retained prefix')
    return {'proof_sha256': RECEIPTS[OBSERVED_FULL_BYTE_DRIVER], 'selected_service_sha256':service,'common_client_sha256':client,
            'payload_bytes_visible':True,'middle_terms':1,'first_item_mismatches_in_fixture':[3,6],
            'requires_same_row_correspondence':True,'production_probability':None}


def selected_committed_tcp_reader(name, service, client, evidence):
    item = evidence[COMMITTED_TCP_READER]
    fragment, cursor, ingress = (evidence[p] for p in
        (STOPPED_NATIVE_FRAGMENT_DRIVER, NATIVE_PARTIAL_HANDSHAKE_STOP, SECOND_FLIGHT_INGRESS))
    parents = (STOPPED_NATIVE_FRAGMENT_DRIVER, NATIVE_PARTIAL_HANDSHAKE_STOP, SECOND_FLIGHT_INGRESS)
    if (item['schema'] != 1 or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != fragment['images'] or item['images'][name] != service
            or ingress['services'][name]['elf_sha256'] != service
            or item['images']['client'] != client or cursor['client_sha256'] != client
            or item['native_reader_sha256'] != cursor['cuts']['runner_sha256']
            or item['native_tools_sha256'] != fragment['native_tools_sha256']
            or item['service_runners'] != {'framed': 'b22516a3ac4ec3d88f22736c85c9f1438f39ab6e8358f0d82d37b76b730df156', 'original': '7a01b551d44c52af8e2f95c37a95c00601973a93707a2849f20ed48b9b8280d4'}):
        raise ValueError('committed TCP reader selects different client, responder, fixture or parent')
    rows = item['observations']
    digest = hashlib.sha256(json.dumps(rows, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    expected_group = {'pair_runs': 54, 'native_returns': 108, 'complete_channels': 4,
                      'partial_io_returns': 104, 'scenarios_sha256': digest}
    if (digest != '963ece9914a3ea4a2d2ce7c4fc9a04eba9a6a7f3aebbff3c420281f039e9e4f3' or item['scope'] != {'attestation_executed': False, 'distinct_valid_handshakes': 2, 'distribution_claim': False, 'exact_returned_receive_counts': True, 'exhaustive_proper_half_close_offsets_per_connection': 52, 'guest_channel_keys_and_saved_packets_checked': True, 'guest_partial_buffers_observed': False, 'kernel_queue_peek_before_clients': True, 'partial_value_basis': 'committed sender bytes plus observed counts', 'pending_basis': 'open traced syscall, no returned count, empty endpoint queue, guest still live', 'production_socket_association_proved': False, 'separate_connections': 2, 'synthetic_public_ready_inputs': True, 'transport': 'IPv4 loopback TCP'}
            or item['native_connect']['pc'] != '0x382a44'
            or item['profiles'] != {s + '/' + cpu: expected_group for s in ('original', 'framed')
                                    for cpu in ('max', 'cortex-a53')}
            or rows['staggered_pair']['pending'] != [['A', [2, 2]], ['B', [17, 35]], ['A', [2, 2]]]
            or set(rows['half_closed_pairs']) != {str(i) for i in range(53)}
            or any(rows['identities']['A'][k] == rows['identities']['B'][k] for k in rows['identities']['A'])):
        raise ValueError('committed TCP reader changes the socket observations, return counts or scope')
    return {'proof_sha256': RECEIPTS[COMMITTED_TCP_READER], 'client_sha256': client,
            'service_sha256': service, 'transport': item['scope']['transport'],
            'per_cpu': expected_group, 'partial_guest_buffers_observed': False,
            'staggered_pair_pending': rows['staggered_pair']['pending'], 'production_probability': None}


def selected_stopped_native_fragments(name, service, client, evidence):
    item = evidence[STOPPED_NATIVE_FRAGMENT_DRIVER]
    observer = evidence[OBSERVED_FULL_BYTE_DRIVER]
    cursor = evidence[NATIVE_PARTIAL_HANDSHAKE_STOP]
    ingress = evidence[SECOND_FLIGHT_INGRESS]
    predecessors = (OBSERVED_FULL_BYTE_DRIVER, NATIVE_PARTIAL_HANDSHAKE_STOP, SECOND_FLIGHT_INGRESS)
    scope = item['scope']
    if (item['schema'] != 'stopped-native-fragment-driver-v1' or item['parents_sha256'] !=
            {path:RECEIPTS[path] for path in predecessors} or item['game_sha256'] != cursor['game_sha256']
            or not item['images']['client'] == client == cursor['client_sha256'] == ingress['client_elf_sha256']
            or not item['images'][name] == service == ingress['services'][name]['elf_sha256'] == observer['native_image_roles'][name]['service_sha256']
            or not item['native_tools_sha256'] == ingress['tools_sha256'] == cursor['native_tools_sha256']
            or item['tools_sha256'] != cursor['tools_sha256'] or item['strict_scheduler'] != cursor['strict_verus']
            or scope['phase'] != 'client second-flight positive-demand reads' or scope['application_error'] != 'literal_observation::errors'
            or scope['first'] != 'fragment_driver::stopped' or scope['mass'] != 'fragment_driver::counted'
            or scope['public_cursor'] != 'fragment_driver::Cursor::on_return' or scope['on_eof'] != 'addressed returned zero'
            or scope['pending_emits'] != 0 or scope['global_terminal_on_eof'] is not False
            or scope['same_row_fragment_shape_required'] is not True or scope['production_probability'] is not None
            or scope['external_feedback_law'] is not None):
        raise ValueError('stopped native fragments differ in observer, selected image, cursor, EOF or law')
    for cpu in ('max','cortex-a53'):
        sampled = item['native'][cpu]
        archived = cursor['cuts']['profiles'][cpu]
        costs = sampled['unit_weight_final_errors']
        if (sampled['proper_eof_offsets'] != len(archived['proper_offsets']) or sampled['complete_controls'] != 1
                or sampled['participating_responders'] != ['framed','original'] or sampled['observation_comparisons'] != 2460
                or sampled['retained_first_frame_sha256'] != cursor['cuts']['first_frame_sha256']
                or sampled['source_after_eof_calls'] != archived['after_EOF_addressed_calls']
                or len(sampled['same_syscall_word_sha256']) != 64 or costs['exact/run'] != 0 or
                (costs['fifth/run'],costs['last/run'],costs['fifth/prior'],costs['last/one_read']) != (48,1,0,0)):
            raise ValueError('stopped native fragments differ on returned bytes, public stop or partial read')
    return {'proof_sha256':RECEIPTS[STOPPED_NATIVE_FRAGMENT_DRIVER],'selected_service_sha256':service,
            'common_client_sha256':client,'maximum_partial_second_flight':51,'pending_emits':0,
            'eof_is_observed_read':True,'requires_same_row_fragment_law':True,'production_probability':None}


def selected_stopped_committed_reader(name, service, client, evidence):
    item=evidence[STOPPED_COMMITTED_READER]
    fifo=evidence[MULTIPLEXED_RELAY]
    fragments=evidence[STOPPED_NATIVE_FRAGMENT_DRIVER]
    full=evidence[OBSERVED_FULL_BYTE_DRIVER]
    parents=(MULTIPLEXED_RELAY,STOPPED_NATIVE_FRAGMENT_DRIVER,OBSERVED_FULL_BYTE_DRIVER)
    scope=item['scope']
    if (item['schema']!='stopped-committed-reader-v1' or item['parents_sha256']!={p:RECEIPTS[p] for p in parents}
            or item['images']!=fragments['images'] or item['images'][name]!=service or item['images']['client']!=client
            or full['native_image_roles'][name]['service_sha256']!=service or full['native_image_roles'][name]['client_sha256']!=client
            or item['packet_game_sha256']!=fragments['game_sha256'] or item['tools_sha256']!=fragments['tools_sha256']
            or item['staged_sha256']['multiplexed_session_relay.rs']!=fifo['staged_modules_sha256']['multiplexed_session_relay.rs']
            or fifo['requires_correct_connection_association'] is not True
            or scope['theorem']!='observer::same_vote' or scope['passive_observer']!='observer::original_stop'
            or scope['byte_origin']!='observer::byte_origin' or scope['missing_return_emits_eof'] is not False
            or scope['initial_backlog']!='replayed public prehistory or empty' or scope['write_cost_retained'] is not True
            or scope['hidden_enqueues_public'] is not False or scope['qualified_external_eof_required'] is not True
            or scope['underlying_os_stream_law'] is not None or scope['production_probability'] is not None):
        raise ValueError('committed reader differs on stream provenance, stopped policy or selected service')
    runtime=item['runtime']
    counts={k:(v['mixed_events'],v['addressed_read_events']) for k,v in runtime['scenarios'].items()}
    if (runtime['socket_or_native_execution_in_this_checker'] is not False or runtime['invalid_eof_rejections']!=3
            or runtime['stopped_comparisons']!=136 or counts!={'pending':(13,2),'closed_with_backlog':(17,3),
            'reported_eof':(19,4),'alternate_future':(15,3),'same_octets_foreign':(9,1)}):
        raise ValueError('committed reader differs on passive projection, pending outcomes or witness')
    return {'proof_sha256':RECEIPTS[STOPPED_COMMITTED_READER],'selected_service_sha256':service,
            'common_client_sha256':client,'additional_read_content_cost_on_qualified_rows':0,
            'original_write_cost_retained':True,'qualified_external_eof_required':True,'production_probability':None}


def selected_bounded_committed_reader(name, service, client, evidence):
    item = evidence[BOUNDED_COMMITTED_READER]
    stream = evidence[STOPPED_COMMITTED_READER]
    tcp = evidence[COMMITTED_TCP_READER]
    expected = {path: RECEIPTS[path] for path in (STOPPED_COMMITTED_READER, COMMITTED_TCP_READER)}
    if (item['schema'] != 'bounded-committed-reader/v1' or item['parents_sha256'] != expected
            or item['images'] != stream['images'] or item['images'] != tcp['images']
            or item['images'][name] != service or item['images']['client'] != client
            or item['packet_game_sha256'] != stream['packet_game_sha256'] or item['tools_sha256'] != stream['tools_sha256']
            or item['strict_join'] != stream['strict_joined'] + 26):
        raise ValueError('bounded stream reader changed the source FIFO, native fixture or verified stage')
    scope = item['scope']
    fixture = item['fixture']
    if (scope['copy_iterations'] != '2 * consumed + unread across registered lanes'
            or scope['max_from_delivered_budget'] != '2 * b + sum of provisioned lane capacities'
            or scope['returns'] != 'bounded::dispatch' or scope['all_prefixes'] != 'bounded::protocol_input_budget'
            or scope['routing'] != 'direct public lifetime and direction index' or scope['allocates_in_step'] is not False
            or scope['needs_valid_receiver_commitment'] is not True or scope['needs_ordinary_preallocated_storage'] is not True
            or scope['includes_original_ciphertext_generation'] is not False or scope['deployment_time'] is not None
            or fixture['tcp_archive'] != {'cases': 53, 'committed_bytes': 2756, 'notices': 818, 'read_bytes': 2756} or fixture['four_lane_stress'] != {'byte_steps': 802, 'capacity_per_lane': 7, 'committed': 407, 'final_unread': 12, 'notices': 501, 'returned': 395}):
        raise ValueError('bounded stream reader changed the queue cost, public provenance or qualified scope')
    return {'proof_sha256': RECEIPTS[BOUNDED_COMMITTED_READER], 'parents_sha256': expected,
            'common_client_sha256': client, 'selected_service_sha256': service, 'scope': scope,
            'tcp_half_close_pairs': fixture['tcp_archive']['cases']}


def selected_stopped_reader_schedule_loss(name, service, client, evidence):
    x = evidence[STOPPED_READER_SCHEDULE_LOSS]
    full = evidence[OBSERVED_FULL_BYTE_DRIVER]
    physical = evidence[STOPPED_COMMITTED_READER]
    tcp = evidence[COMMITTED_TCP_READER]
    direct = (OBSERVED_FULL_BYTE_DRIVER, STOPPED_COMMITTED_READER, COMMITTED_TCP_READER)
    s = x['scope']
    source = x['common_stage_sha256']
    if (x['schema'] != 'stopped-reader-schedule-loss-v1'
            or x['parents_sha256'] != {p: RECEIPTS[p] for p in direct}
            or x['tools_sha256'] != full['tools_sha256'] or x['tools_sha256'] != physical['tools_sha256']
            or x['images'] != physical['images'] or x['images'] != tcp['images']
            or x['images'][name] != service or x['images']['client'] != client
            or x['game_sha256'] != physical['packet_game_sha256']
            or x['strict_imports'] != [full['strict_prerequisites'], full['strict_query_driver']]
            or x['strict_application'] != 1037 or x['strict_executable'] != 330
            or len(x['semantic_controls']) != 9
            or source['observer.rs'] != physical['staged_sha256']['observer.rs']
            or source['multiplexed_session_relay.rs'] != physical['staged_sha256']['multiplexed_session_relay.rs']
            or source['literal_observation.rs'] != full['inputs_sha256']['proof/observed-full-byte-driver/observation.rs']):
        raise ValueError('reader schedule loss selected different physical rows, driver, game or images')
    if (s['application'] != 'reader_application::complete' or s['realization'] != 'physical_schedule::read_only'
            or s['weighted_bound'] != 'schedule_loss::counted' or s['ambiguity_bound'] != 'schedule_loss::ambiguous'
            or s['physical_measure'] != 'same positive source row has a qualified FIFO realization'
            or s['buckets'] != ['MissingReturn', 'ExtraReturn', 'Label', 'Payload']
            or s['per_arm_additional_numerator'] != '2*W*N*(schedule+payload)'
            or s['per_arm_denominator'] != '2*A*W*N' or s['direct_additional_numerator'] != 'W*(B*EL+A*ER)'
            or s['direct_denominator'] != '2*A*B*W' or s['middle_terms'] != 1
            or any(s[k] is not True for k in ('first_only', 'passive_owner_projection', 'one_shared_simulator',
                   'prior_write_generation_cost_retained', 'separate_adaptive_feedback_requires_prefix_realization'))
            or any(s[k] is not False for k in ('exact_coded_word_required', 'pending_is_public_terminal',
                   'coding_rule_discloses_ghost_commits'))
            or s['universal_os_law'] is not None or s['deployment_schedule_probability'] is not None):
        raise ValueError('reader schedule loss differs on shared observation, first disagreement or denominators')
    rt = x['runtime']
    numbers = lambda c: tuple(rt['reports'][str(c)][k] for k in ('weight','native_yes','coded_yes','schedule','payload'))
    if (rt['native_reexecution'] is not False or rt['comparisons'] != 36 or rt['installations'] != 1
            or rt['rank_count'] != 8 or rt['archived_cpu_profiles'] != sorted(tcp['profiles'])
            or numbers(0) != (31,0,0,0,0) or numbers(9) != (31, 8, 22, 14, 7)
            or rt['physical_views']['eof2'] != [2,0] or rt['physical_views']['pending'] != [2]
            or rt['reports']['9']['first']['invented_eof_at_pending'] != '1:extra'
            or rt['reports']['9']['first']['spurious_terminal'] != '1:label'
            or rt['reports']['9']['first']['wrong_contents'] != '1:payload'):
        raise ValueError('reader schedule loss differs on archived returns, finite example or previously stopped suffix')
    return {'proof_sha256': RECEIPTS[STOPPED_READER_SCHEDULE_LOSS], 'selected_service_sha256': service,
            'common_client_sha256': client, 'application': s['application'], 'middle_terms': s['middle_terms'],
            'requires_exact_coded_word': False, 'per_arm_additional_ticket_loss': '(schedule+payload)/arm_weight',
            'deployment_schedule_probability': None}


def selected_total_public_rank(name, service, client, evidence):
    proof = evidence[TOTAL_PUBLIC_RANK]
    parent = evidence[STOPPED_READER_SCHEDULE_LOSS]
    scope = proof['scope']
    if (proof['schema'] != 'total-public-rank-v1'
            or proof['parents_sha256'] != {STOPPED_READER_SCHEDULE_LOSS: RECEIPTS[STOPPED_READER_SCHEDULE_LOSS]}
            or proof['images'] != parent['images'] or (proof['images'][name], proof['images']['client']) != (service, client)
            or proof['game_sha256'] != parent['game_sha256'] or proof['tools_sha256'] != parent['tools_sha256']
            or proof['strict_imports'] != parent['strict_imports']
            or proof['strict_application'] <= parent['strict_application'] or proof['strict_executable'] <= parent['strict_executable']
            or len(proof['semantic_controls']) != 6
            or scope['entry'] != 'total_rank::observe_bytes' or scope['application'] != 'reader_application::wide_draw::application'
            or scope['mass_max'] != 2**32-1 or scope['entropy_space'] != 2**128 or scope['uniform_draw_bits'] != 128
            or scope['conditional_rank_error'] != 'j*(T-j)/(T*N), j=N mod T' or scope['uniform_strict_bits'] != 98
            or scope['zero_rejection_for_positive_mass'] is not True or scope['preserves_original_stopping_rule'] is not True
            or scope['public_common_table_and_calibration_required'] is not True
            or scope['draw_independent_of_table_bits_and_private_inputs_required'] is not True
            or scope['packet_middle_terms'] != 1 or scope['two_arm_direct_guess_changed'] is not False
            or scope['deployment_entropy_or_time'] is not None):
        raise ValueError('total public rank changes sampler, original application, entropy or release assumptions')
    return {'proof_sha256': RECEIPTS[TOTAL_PUBLIC_RANK], 'selected_service_sha256': service,
            'common_client_sha256': client, 'packet_game_sha256': proof['game_sha256'], 'scope': scope}


def selected_stopped_ring_schedule(name, service, client, evidence):
    x = evidence[STOPPED_RING_SCHEDULE]
    original = evidence[STOPPED_READER_SCHEDULE_LOSS]
    ring = evidence[BOUNDED_COMMITTED_READER]
    s = x['scope']
    if (x['schema'] != 'stopped-ring-schedule-v1'
            or x['parents_sha256'] != {k: RECEIPTS[k] for k in (STOPPED_READER_SCHEDULE_LOSS, BOUNDED_COMMITTED_READER)}
            or x['images'] != original['images'] or x['images'] != ring['images']
            or x['images'][name] != service or x['images']['client'] != client
            or x['game_sha256'] != original['game_sha256'] or x['game_sha256'] != ring['packet_game_sha256']
            or x['tools_sha256'] != original['tools_sha256'] or x['tools_sha256'] != ring['tools_sha256']
            or x['inherited_application'] != original['strict_application'] or x['strict_join'] != 387
            or x['staged_sha256']['bounded.rs'] != ring['inputs_sha256']['proof/bounded-committed-reader/bounded.rs']
            or x['staged_sha256']['ring.rs'] != ring['inputs_sha256']['proof/bounded-committed-reader/ring.rs']
            or any(x['staged_sha256'][k] != original['common_stage_sha256'][k]
                   for k in ('observer.rs','reader_compare.rs','reader_physical.rs'))):
        raise ValueError('stopped ring schedule selects different application, mutable dispatcher or native profile')
    if (s['consumer'] != 'ring_driver::run' or s['actual_dispatch'] != 'bounded::dispatch'
            or s['population'] != 'ring_transfer::population' or s['gate'] != 'ring_driver::Retained'
            or s['on_resource_failure'] != 'ring_capacity::fallback'
            or s['disposition'] != 'same passive reached physical prefix, both discrepancy counts unchanged'
            or s['byte_work'] != '2*consumed+unread' or s['workspace_limit'] != '2*b+K'
            or s['weighted_limit'] != 'A*(2*b+K)'
            or any(s[k] is not False for k in ('stopped_tail_capacity_required','pending_is_eof',
                                              'includes_observer_history_cost','includes_write_generation'))
            or s['qualified_addressed_rows_required'] is not True or s['unqualified_failure_mass_requires_bound'] is not True
            or s['whole_simulator_time'] is not None or s['deployment_probability'] is not None):
        raise ValueError('stopped ring schedule differs on the charged cutoff, failure allowance or scope')
    rt=x['runtime']
    if (rt['comparisons'] != original['runtime']['comparisons'] or rt['workspace_cells'] != 16
            or rt['lanes'] != 4 or rt['capacity_per_lane'] != 4 or rt['native_reexecution'] is not False
            or rt['stopped_before_oversized_future'] is not True or rt['prior_terminal_and_open_cuts'] is not True
            or rt['resource_outcomes'] != ['NoRoom','ShortOutput'] or rt['retry_preserved_bytes'] != '0102'
            or set(rt['work']) != {'0','1','9'} or set(rt['tallies']) != set(rt['work'])
            or rt['work']['9']['copy_sum'] != 317 or rt['work']['0']['copy_sum'] != 0):
        raise ValueError('stopped ring schedule differs on the actual cut, short buffer or resource outcome')
    for cut in ('0','1','9'):
        row=rt['work'][cut]
        report=original['runtime']['reports'][cut]
        if (row['tickets'] != report['weight'] or row['copy_sum'] != 2*row['delivered_sum']+row['unread_sum']
                or rt['tallies'][cut] != {k: report[k] for k in ('schedule','payload','native_yes','coded_yes')}):
            raise ValueError('stopped ring schedule changes a weighted discrepancy or dispatched byte count')
    return {'proof_sha256': RECEIPTS[STOPPED_RING_SCHEDULE], 'selected_service_sha256': service,
            'common_client_sha256': client,'copy_limit': s['workspace_limit'],'both_first_discrepancy_counts_preserved': True,
            'whole_simulator_time': None, 'deployment_probability': None}


def selected_generated_responder_commit(name,service,client,evidence):
    x=evidence[GENERATED_RESPONDER_COMMIT]
    ring=evidence[STOPPED_RING_SCHEDULE]
    tcp=evidence[COMMITTED_TCP_READER]
    source=evidence[SOURCE_TRANSPORT_HANDOFF]['input_sha256']
    authority='proof/noise-packets/response_authority_evidence.json'
    parents={k:RECEIPTS[k] for k in (STOPPED_RING_SCHEDULE,COMMITTED_TCP_READER,SOURCE_TRANSPORT_HANDOFF)}
    parents[authority]=source[authority]
    if (x['schema']!='generated-responder-commit-v1' or x['parents_sha256']!=parents
            or x['images']!=tcp['images'] or x['images']!=ring['images']
            or x['images'][name]!=service or x['images']['client']!=client
            or x['game_sha256']!=ring['game_sha256'] or x['tools_sha256']!=ring['tools_sha256']
            or x['strict_join']!=464 or len(x['semantic_controls'])!=7
            or any(x['inputs_sha256'][p]!=source[p] for p in ('tee/Cargo.lock','tee/src/noise.rs','tee/src/memory.rs'))
            or any(x['staged_sha256'][p]!=ring['staged_sha256'][p] for p in ('bounded.rs','observer.rs','ring.rs','reader_compare.rs'))):
        raise ValueError('generated responder commit selects different source, game, FIFO or native profile')
    s=x['scope']
    rt=x['runtime']
    if (s['entry']!='generated_commit::Setup::receive' or s['source']!='noise_nk::finish_responder'
            or s['generator']!='generated_flight::generate' or s['commit']!='generated_commit::Writer::tick'
            or s['read']!='generated_commit::read' or s['loss']!='schedule_loss::unit' or s['framed_bytes']!=52
            or s['external_ciphertext_input'] is not False or s['requires_session_and_key_coupling'] is not True
            or any(s[k] is not None for k in ('production_key_law','production_probability','whole_simulator_time'))
            or rt['destinations']!=[1,3] or rt['grouping']!=[2,2,13,35] or not rt['closed_lane']
            or rt['ordinary_native_reexecution'] is not False or not rt['source_rust_reexecuted']
            or any(rt[k] is not True for k in ('same_code_retry_after_full','rejected_wrong_destination',
                   'cutoff_suppresses_retry','early_table_end','rejected_draw','rejected_short_first'))):
        raise ValueError('generated responder commit changes the stop, source inputs or key correspondence')
    for label in ('A','B'):
        row=rt['identities'][label]
        prior=tcp['observations']['identities'][label]
        if (row['first']!=prior['first'] or row['second']!=prior['second'] or row['changed']==row['second']
                or row['checked_offsets']!=53 or not 5<=row['first_charged']<=52
                or row['charged_offsets']!=53-row['first_charged'] or row['mixed_loss']!=7 or row['mixed_total']!=12):
            raise ValueError('generated responder commit differs from native identity or waives reached wrong bytes')
    return {'proof_sha256':RECEIPTS[GENERATED_RESPONDER_COMMIT],'selected_service_sha256':service,
            'common_client_sha256':client,'generated_framed_bytes':52,'fixture_mismatch_tickets':[7,12],
            'production_key_law':None,'deployment_probability':None}


def selected_total_responder_enrollment(name,service,client,evidence):
    x=evidence[TOTAL_RESPONDER_ENROLLMENT]
    g=evidence[GENERATED_RESPONDER_COMMIT]
    r=evidence[TOTAL_PUBLIC_RANK]
    s=x['scope']
    if (x['schema']!='total-responder-enrollment-v1'
            or x['parents_sha256']!={k:RECEIPTS[k] for k in (TOTAL_PUBLIC_RANK,GENERATED_RESPONDER_COMMIT)}
            or x['images']!=g['images'] or x['images']!=r['images'] or x['images'][name]!=service or x['images']['client']!=client
            or x['game_sha256']!=r['game_sha256'] or x['game_sha256']!=g['game_sha256']
            or x['tools_sha256']!=r['tools_sha256'] or x['tools_sha256']!=g['tools_sha256']
            or x['staged_rank']!=r['inputs_sha256']['proof/total-public-rank/rank.rs']
            or x['source_writer']!=g['staged_sha256']['this_emit.rs']
            or x['strict_parent_application']!=r['strict_application'] or x['strict_join']<=g['strict_join']
            or len(x['semantic_controls'])!=6):
        raise ValueError('total responder enrollment changes the bound program, common rank or service')
    if (s['install']!='enrollment::install' or s['writer']!='enrollment::Ticket::prepare'
            or s['observer']!='enrollment::Ticket::observe' or s['receive']!='enrollment::receive'
            or s['rank_draw_bits']!=128 or s['mass_bits']!=32
            or s['positive_rank_refusal'] is not False or s['changes_executable_parent'] is not False
            or s['same_public_driver'] is not True or s['same_residue'] is not True
            or s['zero_priority']!=['Stopped','NoFlight','NoRank']
            or s['single_joint_statistical_cost']!='j*(T-j)/(T*2^128)'
            or s['public_draw_exposed_independently'] is not False
            or s['requires_key_session_and_schedule_coupling'] is not True
            or s['production_entropy'] is not None or s['deployment_probability'] is not None):
        raise ValueError('total responder enrollment changes source order, rank cost or deployment assumptions')
    rt=x['runtime']
    if (rt['archive_identities']!=g['runtime']['identities'] or rt['pairings']!=4 or rt['per_pair']!=96
            or rt['masses']!=[1,3,17,2**31,2**31+1,2**32-1] or rt['positive_u128_refusals']!=0
            or rt['old_u32_refusals_per_pair']!=16
            or rt['group_histogram']!={'1': 38, '2': 4, '4': 54}
            or rt['retains_prior'] is not True or rt['all_consumed_slices_checked'] is not True
            or rt['zero_stopped_bad_first_and_no_rank'] is not True or rt['native_reexecution'] is not False):
        raise ValueError('total responder enrollment changes observed writer groups or cutoff coverage')
    return {'proof_sha256':RECEIPTS[TOTAL_RESPONDER_ENROLLMENT], 'selected_service_sha256':service,
            'common_client_sha256':client,'simulator_rank_bits':128,'positive_rank_refusal':False,
            'shared_rank_charge':s['single_joint_statistical_cost'],'deployment_probability':None}


def selected_received_byte_receipt_budget(name,service,client,evidence):
    x=evidence[RECEIVED_BYTE_RECEIPT_BUDGET]
    parent=evidence[METERED_RECEIPT_BANK]
    socket='proof/paired-socket-prefix-projection/evidence.json'
    source=evidence[socket]
    s=x['scope']
    if (x['schema']!='received-byte-receipt-budget-v1'
            or x['parents_sha256']!={METERED_RECEIPT_BANK:RECEIPTS[METERED_RECEIPT_BANK],socket:RECEIPTS[socket]}
            or x['images']!=parent['images'] or x['images']['service_sha256'][name]!=service
            or x['images']['client_sha256']!=client or source['native_client_sha256']!=client
            or x['tools_sha256']!=parent['tools_sha256'] or x['production_boundary_tree_sha256']!=parent['production_boundary_tree_sha256']
            or x['strict_no_cheating']!=67 or len(x['controls'])!=10
            or s['phase']!='post-request response' or s['wire_quantity']!='sum of positive response-phase read_once returns since per-address enrollment'
            or s['header_bytes_plus_body_bytes']!='R' or s['digest_calls_upper']!='min(c,R//30)'
            or s['digest_input_bytes_upper']!='min(R-4*P,61466*c)' or s['compression_blocks_upper']!='min(961*P,(R+68*P)//64,R//30)'
            or s['receipt_bytes_upper']!='min(36*c,(6*R)//5)' or s['same_addressed_native_read_contract_required'] is not True
            or s['global_delivery_budget_or_native_time'] is not None or s['primitive_advantages'] is not None or s['packet_advantage_terms_added']!=0):
        raise ValueError('received byte receipt budget changes a bound, parent or transport premise')
    profiles=x['executable']['profiles']
    if set(profiles)!=set(source['profiles']) or x['executable']['tight_frame_costs']!={'26':{'R_per_connection':30,'sha256_blocks_per_digest':1,
            'published_per_connection':36},'56':{'R_per_connection':60,'sha256_blocks_per_digest':2,'published_per_connection':36}}:
        raise ValueError('received byte receipt budget changes the sharp executable cases')
    for cpu,paths in profiles.items():
        if set(paths)!=set(source['profiles'][cpu]):raise ValueError('received byte receipt budget omits observed stops')
        for case,result in paths.items():
            actual=source['profiles'][cpu][case]
            recv=[pair[1] for pair in actual['guest_sent_received']]
            cased=case=='eof_after_header'
            if (result['trace_sha256']!=actual['trace_sha256'] or result['native_guest_recv_totals']!=recv or result['handshake_recv_bytes']!=[52,52]
                    or result['received_since_enrollment']!=[n-52 for n in recv] or result['headers']!=8
                    or result['response_body_bytes']!=sum(recv)-104-8 or result['hash_calls']!=(1 if cased else 2)
                    or result['hash_input_bytes']!=32*result['hash_calls'] or result['standard_sha256_blocks']!=result['hash_calls']
                    or result['fresh_trailing_bytes_unconsumed']!=([0,5] if cased else [5,5])):
                raise ValueError('received byte receipt budget changes positive guest returns or hashes')
    return {'proof_sha256':RECEIPTS[RECEIVED_BYTE_RECEIPT_BUDGET],'service_sha256':service,'client_sha256':client,'scope':s,
            'profiles':profiles}


def selected_metered_receipt_bank(name,service,client,evidence):
    x=evidence[METERED_RECEIPT_BANK]
    parent=evidence[PUBLIC_RESPONSE_RECEIPT]
    s=x['scope']
    run=x['executable']
    sha=x['sha256_padding']
    if (x['schema']!='metered-receipt-bank-v1' or x['parents_sha256']!={PUBLIC_RESPONSE_RECEIPT:RECEIPTS[PUBLIC_RESPONSE_RECEIPT]}
            or x['images']!=parent['images'] or x['images']['service_sha256'][name]!=service or x['images']['client_sha256']!=client
            or x['tools_sha256']!=parent['tools_sha256'] or x['production_boundary_tree_sha256']!=parent['production_boundary_tree_sha256']
            or x['strict_full_boundary']!=726 or x['focused_no_cheating']!=45 or len(x['controls'])!=9
            or s['key']!=['lifetime','attempt'] or s['addresses_append_only'] is not True or s['same_hash_provider_for_all_rows'] is not True
            or s['registration_cap_and_consumed_body_budget_required'] is not True or s['original_same_connection_cut_required'] is not True
            or s['packet_advantage_terms_added']!=0 or s['deployment_caps_or_probability'] is not None):
        raise ValueError('metered receipt bank changes the charge, address or source assumptions')
    if (s['digest_calls_upper']!='c' or s['digest_input_bytes_upper']!='min(b,61466*c)' or s['accepted_receipt_bytes_upper']!='36*c'
            or s['sha256_blocks_upper']!='min(961*P,(B+72*P)//64)' or s['consumed_response_header_bytes_upper']!='4*c'
            or run['prefixes']!=52 or run['calls']!=51 or run['standard_sha256_blocks']!=962
            or run['final']!={'registrations':7,'header_bytes':26,'body_bytes':61527,'published':76,'hash_calls':2,'hash_input_bytes':61492}
            or run['digest_inputs']!=[[7,3,61466],[7,2,26]] or run['unfinished_body_bytes']!=8 or run['completed_header_only_body_bytes']!=27
            or sha['lengths_checked']!=61441 or sha['max_blocks']!=961 or sha['first_max_size']!=61432
            or sha['same_bytes_and_calls_distinct_work']!={'bytes':112,'calls':2,'blocks':[3,4]}):
        raise ValueError('metered receipt bank changes a reached workload or the SHA padding bound')
    return {'proof_sha256':RECEIPTS[METERED_RECEIPT_BANK],'service_sha256':service,'client_sha256':client,
            'scope':s,'mixed_prefixes':run['prefixes'],'worked':run['final']}


def selected_public_response_receipt(name, service, client, evidence):
    item = evidence[PUBLIC_RESPONSE_RECEIPT]
    boundary = evidence[APPROVAL_STATEMENT_REUSE]
    socket = evidence[PAIRED_SOCKET_PREFIX_PROJECTION]
    duplex = evidence[DUPLEX_RESPONSE]
    scope = item['scope']
    native = item['runtime']['profiles']
    if (item['schema'] != 'public-response-receipt-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in (APPROVAL_STATEMENT_REUSE, DUPLEX_RESPONSE, PAIRED_SOCKET_PREFIX_PROJECTION)}
            or item['images'] != duplex['archive']['native_image_sha256']
            or item['images']['service_sha256'][name] != service
            or item['images']['client_sha256'] != client or socket['native_client_sha256'] != client
            or item['production_boundary_tree_sha256'] != boundary['production_boundary_tree_sha256']
            or item['tools_sha256'] != duplex['tools_sha256']
            or item['strict_join'] != 692 or len(item['controls']) != 8
            or scope['entry'] != 'online_receipt::Capture::extend' or scope['correspondence'] != 'online_receipt::source_prefix'
            or scope['ciphertext_body_range'] != [26, 61466] or scope['receipt_frame_bytes'] != 36
            or scope['header_only_calls'] != 0 or scope['first_possible_digest_octet'] != 5
            or scope['hash_calls_per_retained_response'] != 1
            or scope['requires_public_attempt_and_transfer_cut'] is not True or scope['requires_same_connection_and_response_bytes'] is not True
            or scope['deployment_probability'] is not None or scope['live_attestation_checked'] is not False
            or item['runtime']['no_expected_octets_in_driver_commands'] is not True
            or set(native) != set(socket['profiles'])):
        raise ValueError('public response receipt changed its primitive, observations or release scope')
    for cpu, cases in socket['profiles'].items():
        if native[cpu].keys() != cases.keys():
            raise ValueError('public response receipt changed its native schedules')
        for key, source in cases.items():
            data = native[cpu][key]
            if (data['trace_sha256'] != source['trace_sha256'] or data['stops'] != source['tested_stops']
                    or data['published_octets'] != source['receipt_octets_at_pair_eof']
                    or data['digest_calls'] != sum(n > 4 for n in data['published_octets'])):
                raise ValueError('public response receipt changed the stopped native comparison')
    return {'proof_sha256': RECEIPTS[PUBLIC_RESPONSE_RECEIPT], 'service_sha256': service, 'client_sha256': client,
            'scope': scope, 'archived_stopping_prefixes': sum(row['stops'] for cases in native.values() for row in cases.values())}


def selected_ideal_responder_origin(name, service, client, evidence):
    item = evidence[IDEAL_RESPONDER_ORIGIN]
    source = evidence[TRANSPARENT_ISSUED_SERVICE]
    history = evidence[CAUSAL_ROUND]
    game = 'proof/ideal-attestation/joint_environment.rs'
    norm = 'assurance/security-experiment.md'
    parents = {path: RECEIPTS[path] for path in (TRANSPARENT_ISSUED_SERVICE, CAUSAL_ROUND)}
    expected_scope = {'address_assumption': 'all slot and factory addresses may be known, guessed, repeated '
                           'or aliased',
     'ambient_reachable_service_forbidden_by_v1': False,
     'authority_binding': 'the enrolled provider, issuer and protected handler must '
                          'implement the selected deployment contracts; type construction '
                          'alone does not attest them',
     'birth': 'supplied affine Local<Seed,..> or same-owner successful return from an '
              'installed factory',
     'deployment_probability': None,
     'enforcement': 'closed safe router, complete inventory of reachable authorized sources '
                    'and no ambient trusted dispatch outside it',
     'entry': 'responder_book::Port::relay -> transparent_driver::run',
     'game': 'joint_environment::ideal, advance, run; original public and private histories '
             'and unaudited terminal state preserved',
     'hidden_audit_is_an_observation': False,
     'ideal_operations': ['Start', 'Connect', 'Submit', 'Complete', 'Stop/Dispose'],
     'issuer_factory_granted_by_v1': False,
     'matched_witness': 'authorized offer return, same-owner retained transport and '
                        'authentic application call under inherited service contracts',
     'physical_occurrence': 'distinct consumed registered slot with same owner and actual '
                            'returned End',
     'prefix_budget': 'consumed before + entered in prefix <= slots before + successful '
                      'allocations in prefix',
     'prefix_theorems': ['responder_book::realized_occurrences', 'responder_public::replay'],
     'public_distinguishing_advantage': None,
     'quantifier': 'all finite coin tapes, initial histories, hosts, private adaptive '
                   'environments, proposals, functionalities, publishers and public command '
                   'decoders in the typed interface',
     'realized_budget': 'distinct occurrence matches <= allocated slots <= successful direct '
                        'admissions + calls to installed factory',
     'rootless_result': 'no trusted allocation or service entry, with unchanged ordinary '
                        'published bytes and private deliveries',
     'setup_in_both_experiments_proved': False,
     'stops_charge_one_slot': True,
     'wrong_owner_or_spent_slot_enters': False}
    expected_examples = {'empty_operation_marks': 5,
     'entered_outcome': 'stopped before the challenge read',
     'entered_slot_order': [1, 0, 2],
     'factory_call_owners': [3, 3, 3, 3],
     'factory_return_owners': [None, 42, 3, 3],
     'last_slot_provision': 'late external admission',
     'new_approved_attestations': 0,
     'new_network_connections': 0,
     'repeat_runs': 2,
     'unbacked_relay': False}
    if (item['schema'] != 'ideal-responder-origin-v1' or item['parents_sha256'] != parents
            or item['images'] != source['images'] or item['images'][name] != service
            or item['images']['client'] != client or item['tools_sha256'] != source['tools_sha256']
            or item['rustc_sha256'] != source['rustc_sha256']
            or item['production_tree_sha256'] != source['production_tree_sha256']
            or item['inputs_sha256'][game] != history['inputs_sha256'][game]
            or item['inputs_sha256'][norm] != source['inputs_sha256'][norm]
            or item['strict_no_cheating'] != 850 or len(item['semantic_controls']) != 7
            or len(item['rust_visibility_controls']) != 3
            or json.dumps(item['scope'], sort_keys=True) != json.dumps(expected_scope, sort_keys=True)
            or json.dumps(item['ordinary'], sort_keys=True) != json.dumps(expected_examples, sort_keys=True)):
        raise ValueError('ideal responder origin changes its source, allocation, public observation or setup scope')
    return {'proof_sha256': RECEIPTS[IDEAL_RESPONDER_ORIGIN], 'service_sha256': service,
            'client_sha256': client, 'parents_sha256': parents, 'scope': item['scope']}


def selected_joint_approval_game(name, service, client, evidence):
    item = evidence[JOINT_APPROVAL_GAME]
    fork = evidence[SINGLE_CHALLENGE_FORK]
    frontier = evidence[FIXED_ROUTE_APPROVAL_FRONTIER]
    parents = {k: RECEIPTS[k] for k in (SINGLE_CHALLENGE_FORK, FIXED_ROUTE_APPROVAL_FRONTIER)}
    profile = frontier['reference_profiles'][name]
    modules = ('joint_source', 'joint_charge', 'joint_ceiling', 'inventory', 'certificate')
    scope = {'actual_approval_probability': None,
     'all_v1_simulators_covered': None,
     'class_theorem': 'certificate::separates_class',
     'disjoint_budget': 'D*outside + charged_collision_pairs <= L',
     'executable_reduction': 'joint_source::recorded',
     'generator_inputs': ['pre-draw public state',
                          'own challenge',
                          'own public-generator tape'],
     'joint_cost_theorem': 'joint_ceiling::ceiling',
     'joint_game_losses_per_pair': 1,
     'known_deployment_game_loss': None,
     'maximum_extra_compare': 1,
     'maximum_extra_verify': 2,
     'pair_denominator': 'W*D^2',
     'physical_epoch_cloned': False,
     'postchallenge_issuer_granted_by_v1': False,
     'postdraw_sign': 0,
     'prior_inventory': 'report-tagged raw Sign messages from the reached Journal at the '
                        'draw cut; no nonce openings',
     'public_copies': 2,
     'public_observer': 'one stock setup::test_offer before private Submit; absent or '
                        'refusal votes zero',
     'single_denominator': 'W*D'}
    stage = item['staged_sha256']
    if (item['schema'] != 'joint-approval-game/v1' or item['parents_sha256'] != parents
            or item['reference_profiles'][name] != profile or item['images'] != frontier['images']
            or profile['trusted_client']['sha256'] != client or profile['service']['sha256'] != service
            or item['signing_game_model_sha256'] != fork['signing_game_model_sha256']
            or item['tools_sha256'] != fork['tools_sha256'] or item['rustc_sha256'] != fork['rustc_sha256']
            or item['historical_original_report'] != fork['historical_original_report']
            or item['strict_parent'] != fork['strict_join'] or item['strict_no_cheating'] != 860
            or any(stage.get(n + '.rs') != item['inputs_sha256']['proof/joint-approval-game/' + n + '.rs'] for n in modules)
            or any(stage.get(n + '.rs') != fork['inputs_sha256']['proof/single-challenge-fork/' + n + '.rs']
                   for n in ('fork_mass', 'fork_source', 'fork_population', 'fork_game', 'fork_origin'))
            or stage.get('lib.rs') != '49b2283c12247aeedb22a7edde45451967de2778e78ae17fa202f7d3f1a514be' or item['scope'] != scope
            or len(item['semantic_controls']) != 8 or item['ordinary']['public_refusal_pairs'] != 9
            or item['ordinary']['minted_attestations'] != 0 or item['ordinary']['external_connections'] != 0
            or item['examples']['hypothetical_joint']['approval_upper'] != '9/25'
            or item['examples']['hypothetical_gap'] != '7/50'):
        raise ValueError('joint approval game changes its chronological stage, measured policy, joint loss or scope')
    return {'proof_sha256': RECEIPTS[JOINT_APPROVAL_GAME], 'parents_sha256': parents,
            'service_sha256': service, 'client_sha256': client, 'policy_sha256': profile['policy_sha256'],
            'scope': item['scope']}


def selected_fixed_route_approval_frontier(name, service, client, evidence):
    item = evidence[FIXED_ROUTE_APPROVAL_FRONTIER]
    original = evidence[FIXED_ROUTE_ISSUED_SERVICE]
    native = evidence[NATIVE_REFERENCE_APPROVAL]['profiles'][name]
    parents = {key: RECEIPTS[key] for key in (FIXED_ROUTE_ISSUED_SERVICE, NATIVE_REFERENCE_APPROVAL, FORWARDED_OFFER_RECEIPT)}
    fields = ('trusted_client', 'service', 'policy_sha256', 'deployment_sha256', 'model', 'eif', 'pcrs')
    measured = {field: native[field] for field in fields}
    modules = ('deadline', 'shadow', 'gap', 'archive', 'common')
    expected_scope = {'budget_condition': 'public price must upper bound every affected participant and nested '
                         'operation before contact; identical prices alone do not establish '
                         'genuine cost or timing',
     'budget_order': ['joint A/Z steps',
                      'epochs',
                      'client attempts',
                      'delivered bytes',
                      'hash/KDF',
                      'DH',
                      'AEAD',
                      'signature verifications'],
     'configured_endpoints': 1,
     'deployment_probability': None,
     'exhausted_controller_can_resume': False,
     'freshness_theorem': 'route_archive::Experiment::calibrated',
     'full_live_joint_law_derived': False,
     'negative_conditions': ['separately justified real approval floor',
                             'exhaustive ideal population for the candidate and faithful '
                             'released stock decision, nonce, bytes, policy and clock',
                             'availability, pre-challenge archive, signature/coverage '
                             'exceptions and unassociated fallback tickets bounded',
                             'for a universal exclusion the ideal upper bound must cover every '
                             'admitted simulator for the same bounded observer and adversary'],
     'observer_theorem': 'route_gap::Experiment::public_approval_gap',
     'operation': 'route_deadline::Fixed::step -> dispatch -> fixed_route::Route::step -> '
                  'Port::relay -> transparent_driver::run',
     'positive_conditions': ['same lawful preconfigured occupied slot and same account in both '
                             'experiments',
                             'same pre-contact public driver and functionality including '
                             'released observations and private deliveries on coupled coins',
                             'at the one reached activation the full public row, private '
                             'deliveries and continuation state agree',
                             'actual readiness, participant scheduling, partial I/O and '
                             'resource costs represented at the chosen round boundary'],
     'positive_theorem': 'route_common::Experiment::same_run',
     'postchallenge_issuer_oracle_added': False,
     'same_responder_theorem': 'route_deadline::approved_same_key',
     'scope_of_stock_tester': 'bounded environment own pre-submit test, exact ordinary '
                              'setup::test_offer -> client::approve under its fixed policy and '
                              'provider',
     'shadow_theorem': 'route_shadow::Experiment::first_contact',
     'shared_service_granted_by_v1': False,
     'unconditional_impossibility': False,
     'unfunded_call_executes': False}
    staged = item['verified_rust']
    if (item['schema'] != 'fixed-route-approval-frontier-v1' or item['parents_sha256'] != parents
            or original['images'] != item['images'] or item['images'][name] != service or item['images']['client'] != client
            or item['reference_profiles'][name] != measured or native['trusted_client']['sha256'] != client
            or native['service']['sha256'] != service or item['parent_modules'] != len(original['staged_sha256'])
            or any(staged.get(file) != pin for file, pin in original['staged_sha256'].items() if file != 'lib.rs')
            or any(staged.get('route_' + n + '.rs') != item['inputs_sha256']['proof/fixed-route-approval-frontier/' + n + '.rs'] for n in modules)
            or item['tools_sha256'] != original['tools_sha256'] or item['rustc_sha256'] != original['rustc_sha256']
            or item['production_tree_sha256'] != original['production_tree_sha256'] or item['strict_no_cheating'] != 890
            or len(item['semantic_controls']) != 10 or json.dumps(item['scope'], sort_keys=True) != json.dumps(expected_scope, sort_keys=True)
            or item['ordinary']['budget_coordinates_refused_before_io'] != 8 or item['ordinary']['empty_offer_approved'] is not False
            or item['ordinary']['live_attestations'] != 0 or item['ordinary']['external_connections'] != 0
            or item['examples']['mixture_without_independence']['public_gap_floor'] != '13/55'):
        raise ValueError('fixed route approval frontier changes its stock tester, funding, profile or setup scope')
    return {'proof_sha256': RECEIPTS[FIXED_ROUTE_APPROVAL_FRONTIER], 'service_sha256': service, 'client_sha256': client,
            'policy_sha256': native['policy_sha256'], 'parents_sha256': parents, 'scope': item['scope']}


def selected_fixed_route_issued_service(name, service, client, evidence):
    item = evidence[FIXED_ROUTE_ISSUED_SERVICE]
    source = evidence[TRANSPARENT_ISSUED_SERVICE]
    origin = evidence[IDEAL_RESPONDER_ORIGIN]
    norm = 'assurance/security-experiment.md'
    parents = {path: RECEIPTS[path] for path in (TRANSPARENT_ISSUED_SERVICE, IDEAL_RESPONDER_ORIGIN)}
    expected_scope = {'active_terminal': 'actual owner, retained handler and IO; closed on every service '
                        'return including stop/refusal',
     'authorized_live_issuer_demonstrated': False,
     'configured_route': 'one preconfigured in-memory public port; no factory, registration '
                         'request or address lookup',
     'credits': 'one charged addressed forward including failed, foreign and spent attempts; '
                'zero before endpoint work',
     'deployment_probability': None,
     'entry': 'fixed_route::provision -> bridge::enroll -> Setup::admit; '
              'fixed_round::dispatch -> Route::step -> Port::relay -> '
              'transparent_driver::run',
     'funds_full_v1_budget': False,
     'includes_private_client_output_in_control': False,
     'issuer_identification': ['prior issuer history',
                               'measurement bytes',
                               'deployment[4]',
                               'request limit',
                               'response limit',
                               'owner',
                               'actual received challenge'],
     'late_stop': 'complete protected call and ciphertext; no receipt required',
     'matched': 'complete authenticated protected call, issued same returned responder, '
                'exact framed response and receipt on mounted IO',
     'maximum_policy_callbacks_per_entry': 4,
     'maximum_service_entries': 1,
     'public_byte_law_equivalence': False,
     'public_input': ['Wait', 'Stop', 'Forward(owner)'],
     'receipt_refusal': 'same issued provider and genuine protected call; original full '
                        'expected receipt input differs',
     'requires_preexisting_legal_provider_in_each_experiment': True,
     'round': 'same publisher permitted inputs; preserved ordinary public and private '
              'histories; exact hidden reachability and debits on every finite cut',
     'route_resource_added_to_functionality': False,
     'unequal_backing': 'same public directive produces equal physical entry indicators iff '
                        'the two live, managed, credited owner predicates agree at that '
                        'directive'}
    expected_examples = {'approved_attestations': 0,
     'complete_receipt_cases': 1,
     'control_cases': ['unprovided',
                       'foreign owner then exhausted',
                       'wait then permanently stopped'],
     'direct_service_cases': 7,
     'external_connections': 0,
     'origin': 'sole supplied fixture provider, original Snow peer, invalid evidence marker',
     'public_handler_called_on_receipt_cases': 3,
     'repeat_runs': 2}
    if (item['schema'] != 'fixed-route-issued-service-v1' or item['parents_sha256'] != parents
            or item['images'] != source['images'] or item['images'][name] != service
            or item['images']['client'] != client or item['tools_sha256'] != source['tools_sha256']
            or item['rustc_sha256'] != source['rustc_sha256']
            or item['production_tree_sha256'] != source['production_tree_sha256']
            or item['images'] != origin['images'] or item['production_tree_sha256'] != origin['production_tree_sha256']
            or item['inputs_sha256'][norm] != source['inputs_sha256'][norm]
            or item['inputs_sha256'][norm] != origin['inputs_sha256'][norm]
            or item['strict_no_cheating'] != 861 or len(item['semantic_controls']) != 8
            or len(item['rust_visibility_controls']) != 4
            or json.dumps(item['scope'], sort_keys=True) != json.dumps(expected_scope, sort_keys=True)
            or json.dumps(item['ordinary'], sort_keys=True) != json.dumps(expected_examples, sort_keys=True)):
        raise ValueError('fixed route issued service changes its source, allocation, public observation or setup scope')
    return {'proof_sha256': RECEIPTS[FIXED_ROUTE_ISSUED_SERVICE], 'service_sha256': service,
            'client_sha256': client, 'parents_sha256': parents, 'scope': item['scope']}


def selected_transparent_issued_service(name, service, client, evidence):
    item = evidence[TRANSPARENT_ISSUED_SERVICE]
    issued = evidence[ISSUED_RESPONDER_FLIGHT]
    previous = evidence[FORWARDED_OFFER_RECEIPT]
    expected_scope = {'actual_issuer': 'the provisioned Provider and its authorized issuance trace on the '
                      'read challenge and generated responder',
     'authorized_private_handler_in_ideal_proved': False,
     'client_cancellation': 'cooperative sampling at phase returns or underlying I/O '
                            'refusal; no asynchronous rollback',
     'deployment_workload_probability': None,
     'entry': 'transparent_driver::run',
     'first': 'original Started::finish on exactly the received 48-byte payload, no local '
              'client token',
     'foreign_action_consumes_port': False,
     'independent_approval': 'same approved offer, challenge, first flight and binding; the '
                             'service performs no client approval',
     'local_sender': 'all 13 receipt-game sender fields derived from the protected response '
                     'and handshake',
     'maximum_public_decisions': 4,
     'native_hardware_attestations': 0,
     'occurrence_premises': ['faithful stopped event export and actual post-cut sender index',
                             'same receipt-side split keys and responder flight',
                             'honest empty handshake payloads and same successful response '
                             'opening'],
     'physical_responder_granted_by_v1': False,
     'protected_entry': 'bridge::enroll; bridge::offer; bridge::first; bridge::application; '
                        'bridge::receipt',
     'public_policy_inputs': ['owner', 'returned phase'],
     'public_receipt': '32 bytes of SHA-256 over flushed response ciphertext, outside the '
                       'four-byte response length',
     'public_test_private_inputs': False,
     'result': 'authenticated original request and actual handler-selected record, sealed on '
               'T2 at nonce zero with empty AD',
     'same_address_io': True,
     'server': 'original composition::serve on the returned channel and retained protected '
               'Handler',
     'stages': ['challenge', 'first', 'request', 'receipt'],
     'stop_reads_or_writes_more': False}
    expected_runtime = {'accepted_attestations': 0,
     'cases_per_owner': 10,
     'completed_receipt_client_bytes': 169,
     'issuer_output': 'invalid two-byte marker; rejected by production COSE parser',
     'network_connections': 0,
     'ordinary_crypto': 'production tee/src/noise.rs and pinned Snow, public test coins',
     'owners': [3, 42],
     'receipt_matches_per_run': 2,
     'repeat_runs': 2,
     'resolved_registry_sha256': 'b22723e1b760f5a15df8b27a87509e45000ee7217b4f15933307f2423c1cfce8',
     'test_handler': 'one fixed public request and response',
     'vendor_rust_and_manifest_sha256': '314a657032dcc624ac5cda10e6158d1c822c7db3eb3f2871b0ad273af433c8d5',
     'verified_complete_client_answers_per_run': 8}
    parents = {path: RECEIPTS[path] for path in (ISSUED_RESPONDER_FLIGHT, ISSUED_RESPONDER_APPLICATION,
                                                FORWARDED_OFFER_RECEIPT, RELAYED_HANDLER_OUTPUT)}
    if (item['schema'] != 'transparent-issued-service-v1' or item['parents_sha256'] != parents
            or item['images'] != issued['images'] or item['images'] != previous['images']
            or item['images'][name] != service or item['images']['client'] != client
            or item['tools_sha256'] != issued['tools_sha256'] or item['rustc_sha256'] != issued['rustc_sha256']
            or item['production_tree_sha256'] != issued['source_tree_sha256']
            or item['production_tree_sha256'] != previous['production_tree_sha256']
            or item['strict_no_cheating'] != 823 or len(item['semantic_controls']) != 8
            or len(item['rust_visibility_controls']) != 5
            or json.dumps(item['scope'], sort_keys=True) != json.dumps(expected_scope, sort_keys=True)
            or json.dumps(item['ordinary'], sort_keys=True) != json.dumps(expected_runtime, sort_keys=True)):
        raise ValueError('transparent issued service changes its selected image, handler, transport, fixture or issuer scope')
    return {'proof_sha256': RECEIPTS[TRANSPARENT_ISSUED_SERVICE], 'service_sha256': service,
            'client_sha256': client, 'parents_sha256': parents, 'scope': item['scope']}


def selected_forwarded_offer_receipt(name, service, client, evidence):
    item = evidence[FORWARDED_OFFER_RECEIPT]
    source = evidence[ISSUED_RESPONDER_APPLICATION]
    game = evidence[PACKET_AUTH_ORIGIN]['game']
    expected_scope = {'charged_tickets': 'union of unassociated, failed receipt correspondence, or '
                        'post-cut matching send among credited tickets',
     'clamped_scalar_tickets': 3618502788666131106986593281521497120414687020801267626233049500247285301248,
     'cutoff': 'after approval and before the fresh client ephemeral draw',
     'deployment_probability': None,
     'endpoint': 'independently executing attested client, one complete observed '
                 'directed receipt frame',
     'event_fields': 13,
     'game': 'one stopped shared-bit game ending at the credited receipt',
     'historical_key': 'SendR with the exact approved static key and prologue',
     'mandatory_ideal_issuer': False,
     'maximum_precomputed_mass': 'min(1,2*m/2^251)',
     'maximum_preimages_per_public_encoding': 2,
     'population': 'integer-weight pre-draw histories with conditionally uniform index '
                   'and independent residual tape',
     'production_entropy_verified': False,
     'public_test': 'directed client write delta equals 153 + fixed public body length '
                    'iff the attributed complete receipt exists',
     'remaining_sender': 'observed same-13-field responder send at or after the cut and '
                         'strictly before the receipt',
     'same_physical_worker_established': False,
     'sampled_field': 'first Noise packet bytes 0..32',
     'source': 'effects::connect (client::approve -> Accepted::finish) -> '
               'effects::request on the same Io',
     'source_association': 'same stopped occurrence, receipt wire, first packet, '
                           'ciphertext and client draw',
     'source_to_game_law_assumed': True,
     'terminal_query': 'receipt',
     'verifies_universal_v1_impossibility': False}
    parents = {'proof/issued-responder-application/evidence.json': '758e837cf1c6fc781424ecd9509e02a8eaa5d4fb8f892c146b6f2b64fafbf30f',
     'proof/packet-authentication-origin/evidence.json': '53bbf6d78e1c6b0e038923a1c51de9a8eaa0429d9eeabc9f85dde05e74dc6fd8',
     'proof/public-key-sampling/quotient-evidence.json': '8f845f14e3e64c5f0799aa02eda45b4039a36d26de9a22dbde4e23f110c3f453'}
    if (item['schema'] != 'forwarded-offer-receipt-v1'
            or item['parents_sha256'] != parents
            or parents[ISSUED_RESPONDER_APPLICATION] != RECEIPTS[ISSUED_RESPONDER_APPLICATION]
            or parents[PACKET_AUTH_ORIGIN] != RECEIPTS[PACKET_AUTH_ORIGIN]
            or item['images'] != source['images'] or item['images'][name] != service
            or item['images']['client'] != client
            or item['production_tree_sha256'] != source['source_tree_sha256']
            or item['tools_sha256'] != source['tools_sha256']
            or item['receipt_query_expression_sha256'] != game['query_expression_sha256']['receipt']
            or item['shared_bit_game_sha256'] != game['game_sha256']
            or item['strict_no_cheating'] != 716 or len(item['controls']) != 8
            or json.dumps(item['scope'], sort_keys=True) != json.dumps(expected_scope, sort_keys=True)):
        raise ValueError('forwarded offer receipt changes its image, query, cutoff or scope')
    return {'proof_sha256': RECEIPTS[FORWARDED_OFFER_RECEIPT],
            'service_sha256': service, 'client_sha256': client,
            'parents_sha256': parents, 'scope': item['scope']}


def selected_issued_responder_application(name, service, client, evidence):
    item = evidence[ISSUED_RESPONDER_APPLICATION]
    previous = evidence[ISSUED_RESPONDER_FLIGHT]
    parents = {
        ISSUED_RESPONDER_FLIGHT: RECEIPTS[ISSUED_RESPONDER_FLIGHT],
        'proof/ideal-attestation/dummy-epoch-evidence.json': 'dec4f8613445141cad3ff64ee0e63c622391efec8e29fafbd25e9f7406dd461e',
        'proof/ideal-attestation/scheduled_ideal_release_evidence.json': '45e39f1a62edc562acaf1ab9bbb5441737830aa23ada279786e4b0f054c28577',
    }
    scope = {
        'board_generation_to_provisioned_reply_assumed': True,
        'complete_request_ciphertext_min': 33,
        'deployment_law': None,
        'entry': 'issued_schedule::advance',
        'ideal_issuer_granted': False,
        'issuer_transport': 'original server::Started::finish returned channel and both approved limits',
        'native_attestation_measurements': 0,
        'native_same_connection_assumed': True,
        'one_shot_per_seat': True,
        'permission': 'Source::write -> Scheduler::write_with_header -> Board::header -> same branded Permit',
        'positive_public_write_at_header_byte': 4,
        'prior_flight_cursor': 0,
        'producer_length_availability_assumed': True,
        'receipt': '32-byte digest of the actually flushed response ciphertext excluding its four-byte header',
        'receipt_hash_after_framed_read': True,
        'receipt_proves_sender_identity': False,
        'released_before_application': 52,
        'request': 'retained receive key, nonce zero, empty AD, exact canonical synthetic request',
        'response': 'retained send key, nonce zero, empty AD, canonical success record with permitted body',
        'retained_ciphertext_limit': 61466,
        'stopped_before_receipt_reads_more': False,
    }
    if (item['schema'] != 'issued-responder-application-v1' or item['parents_sha256'] != parents
            or item['images'] != previous['images'] or item['images'][name] != service or item['images']['client'] != client
            or item['source_tree_sha256'] != previous['source_tree_sha256']
            or item['tools_sha256'] != previous['tools_sha256'] or item['rustc_sha256'] != previous['rustc_sha256']
            or item['strict_no_cheating'] != {'joined_boundary': 825, 'original_source_scheduler': 179} or len(item['semantic_controls']) != 9
            or item['rust_visibility_controls'] != {'extract_hidden_application_channel': 'E0616',
 'extract_receipt_buffer': 'E0616',
 'repeat_a_consumed_receipt': 'E0382',
 'substitute_public_body_without_permit': 'E0624'}
            or json.dumps(item['scope'], sort_keys=True) != json.dumps(scope, sort_keys=True)):
        raise ValueError('issued responder application changes its source, grant, receipt or deployment scope')
    return {'proof_sha256': RECEIPTS[ISSUED_RESPONDER_APPLICATION], 'service_sha256': service,
            'client_sha256': client, 'parents_sha256': parents, 'scope': item['scope']}


def selected_issued_responder_flight(name, service, client, evidence):
    item = evidence[ISSUED_RESPONDER_FLIGHT]
    issued = evidence[FRESH_ISSUER_RESPONDER]
    flight = evidence[CAUSAL_TCP_FLIGHT]
    parents = {key: RECEIPTS[key] for key in (FRESH_ISSUER_RESPONDER, CAUSAL_TCP_FLIGHT)}
    expected_scope = {
        'addressed_owners': 2,
        'approval': 'client::approve on nitro_client::Attested and the same encoded offer and client draw',
        'client_completion': 'client::Accepted::finish on the actually received complete frame',
        'deployment_issuance_law': None,
        'duplicate_owner_enrollment': False,
        'first': 'original server::Started::finish on the already-issued noise_nk::Handshake',
        'issuer': 'server::start_observed on Provider<noise::Noise> with provisioned owner and received challenge',
        'more_v1_issuer_access': False,
        'native_io_correspondence_required': True,
        'new_native_attestation_measurements': 0,
        'pre_first_stop_consumes_only_named_handle': True,
        'scheduler_receives_ephemeral_coin': False,
        'scheduler_receives_static_secret': False,
        'stream': 'causal_participant::Stream::take and stop with the returned channel transcript',
        'wrong_route_consumes_waiting_slot': False,
    }
    if (item['schema'] != 'issued-responder-flight-v1' or item['parents_sha256'] != parents
            or item['images'] != flight['images'] or item['images'][name] != service or item['images']['client'] != client
            or item['source_tree_sha256'] != issued['production_boundary_tree_sha256']
            or item['tools_sha256'] != issued['tools_sha256'] or item['rustc_sha256'] != issued['rustc_sha256']
            or item['strict_no_cheating'] != 781 or len(item['semantic_controls']) != 8
            or item['rust_visibility_controls'] != {'bypass_pair_enrollment': 'E0603',
 'reuse_moved_approval': 'E0382',
 'secret_transport_from_reply': 'E0616',
 'static_from_approved_handle': 'E0616'}
            or json.dumps(item['scope'], sort_keys=True) != json.dumps(expected_scope, sort_keys=True)):
        raise ValueError('issued responder flight changes its owner, verified code or capability scope')
    return {'proof_sha256': RECEIPTS[ISSUED_RESPONDER_FLIGHT], 'parents_sha256': parents,
            'service_sha256': service, 'client_sha256': client, 'scope': item['scope']}


def selected_causal_tcp_flight(name, service, client, evidence):
    flight = evidence[CAUSAL_TCP_FLIGHT]
    tcp = evidence[COMMITTED_TCP_READER]
    participant = flight['participant']
    scope = flight['scope']
    if (flight['schema'] != 'causal-native-tcp-flight-v1'
            or flight['parents_sha256'] != {p: RECEIPTS[p] for p in (COMMITTED_TCP_READER, FEEDBACK_RESPONDER_READER)}
            or participant['parents_sha256'] != {p: RECEIPTS[p] for p in (GENERATED_RESPONDER_COMMIT, FEEDBACK_RESPONDER_READER)}
            or flight['images'] != tcp['images'] or flight['images'][name] != service or flight['images']['client'] != client
            or any(flight[k] != tcp[k] for k in ('native_tools_sha256', 'service_runners', 'native_reader_sha256'))):
        raise ValueError('causal TCP flight uses different checked sources or native artifacts')
    if (participant['strict_join'] != 73 or len(participant['semantic_controls']) != 4
            or participant['protocol_vectors']['rejected_wrong_owner_first'] is not True
            or scope['initial_second_flight_bytes'] != 0 or type(scope['initial_second_flight_bytes']) is not int
            or any(scope[k] is not True for k in ('actual_first_before_generation', 'public_fixture_ready_entry',
                                                   'fresh_initiator_after_source_begin', 'same_seed_across_compared_arms'))
            or scope['attestation_executed'] is not False or scope['source_has_client_ephemeral'] is not False
            or scope['deployment_distribution'] is not None or scope['addresses_per_arm'] != 2):
        raise ValueError('causal TCP flight changes its order, witnesses or deployment scope')
    groups = flight['profiles']
    matrix = flight['observations']['pair_trace_sha256']
    encoded = json.dumps(matrix, sort_keys=True, separators=(',', ':')).encode()
    expected_group = {'matrix_sha256': hashlib.sha256(encoded).hexdigest(), 'fixed_pair_comparisons': 53,
                      'fresh_pair_comparisons': 1, 'fresh_complete_native_client_returns': 4}
    if (set(matrix) != {str(i) for i in range(53)} or len(set(matrix.values())) != 53
            or set(groups) != {p+'/'+c for p in ('original','framed') for c in ('max','cortex-a53')}
            or any(g != expected_group for g in groups.values())):
        raise ValueError('causal TCP flight changes a native CPU/profile comparison')
    return {'proof_sha256': RECEIPTS[CAUSAL_TCP_FLIGHT], 'service_sha256': service, 'client_sha256': client,
            'strict_source_obligations': participant['strict_join'], 'public_ready_fixture': True,
            'native_first_before_reply': True, 'initial_reply_bytes': 0, 'deployment_probability': None}


def selected_feedback_responder_reader(name,service,client,evidence):
    x=evidence[FEEDBACK_RESPONDER_READER]
    en=evidence[TOTAL_RESPONDER_ENROLLMENT]
    tcp=evidence[COMMITTED_TCP_READER]
    ring=evidence[STOPPED_RING_SCHEDULE]
    if (x['schema']!='feedback-responder-reader-v1'
            or x['parents_sha256']!={k:RECEIPTS[k] for k in (TOTAL_RESPONDER_ENROLLMENT,COMMITTED_TCP_READER)}
            or x['images']!=tcp['images'] or x['images']!=en['images']
            or x['images'][name]!=service or x['images']['client']!=client
            or x['game_sha256']!=en['game_sha256'] or x['tools_sha256']!=en['tools_sha256']
            or x['strict_parent']!=en['strict_join'] or x['strict_join']!=510
            or x['staged_sha256']['wide_rank.rs']!=en['staged_rank']
            or any(x['staged_sha256'][n]!=ring['staged_sha256'][n] for n in ('bounded.rs','current_drive.rs','reader_physical.rs','reader_compare.rs'))
            or len(x['semantic_controls'])!=8):
        raise ValueError('feedback responder reader changes the selected native, FIFO or shared-rank proof')
    s=x['scope']
    if (s['enrolled']!='enrollment::receive' or s['read']!='feedback_reader::Session::next'
            or s['generation']!='generated_commit::Writer::tick' or s['gate']!='ring_driver::Retained'
            or s['peer_window']!='feedback_comparison::against' or s['pair']!='feedback_comparison::pair'
            or s['native_source']!='physical_schedule::recovered' or s['loss']!='schedule_loss::unit'
            or s['max_owner_returns_per_window']!=1 or s['hidden_notice_stop'] is not False
            or s['idle_is_eof'] is not False or s['maximum_read_required_of_native'] is not False
            or s['read_cap_uses_returned_history'] is not True or s['aligned_window_law_required'] is not True
            or s['prior_handshake_chronology_matched_by_archive'] is not False
            or any(s[k] is not None for k in ('fresh_reference_key_law','deployment_probability','whole_simulator_time'))):
        raise ValueError('feedback responder reader changes its cutoff, queue model or native law')
    rt=x['runtime']
    if (rt['identities']!=en['runtime']['archive_identities'] or rt['destinations']!=[1,3] or rt['cutoffs']!=53
            or rt['write_schedules']!=['one_commit','pending_then_split']
            or (rt['traces'],rt['positive_reads'],rt['eof'],rt['prior_pending'])!=(424,800,416,212)
            or rt['mixed_positive_counts']!=[[2,2],[2,3],[2,2]] or rt['mixed_class']!=['matched','label','payload']
            or rt['staggered_owner_projections']!=4 or rt['staggered_pending_by_identity']!={key:[pos for name,pos in tcp['observations']['staggered_pair']['pending'] if name==key] for key in ('A','B')}
            or rt['native_reexecution'] is not False or rt['blocked_choice_survives_feedback'] is not True
            or rt['stopped_tail_suppressed'] is not True):
        raise ValueError('feedback responder reader changes reached return counts, native cases or mismatch charges')
    return {'proof_sha256':RECEIPTS[FEEDBACK_RESPONDER_READER],'selected_service_sha256':service,
            'common_client_sha256':client,'conditional_model_comparisons':rt['traces'],
            'aligned_window_law_required':True,'deployment_probability':None}


def selected_single_challenge_fork(evidence):
    item = evidence[SINGLE_CHALLENGE_FORK]
    parent = evidence[APPROVAL_STATEMENT_REUSE]
    s = item['scope']
    examples = item['examples']
    if (item['schema'] != 'single-challenge-fork/v1'
            or item['parents_sha256'] != {APPROVAL_STATEMENT_REUSE: RECEIPTS[APPROVAL_STATEMENT_REUSE]}
            or item['production_boundary_tree_sha256'] != parent['production_boundary_tree_sha256']
            or item['tools_sha256'] != parent['tools_sha256'] or item['rustc_sha256'] != parent['rustc_sha256']
            or item['signing_game_model_sha256'] != parent['cryptoverif']['model_sha256']
            or item['historical_original_report'] != parent['native']
            or item['strict_parent'] != parent['strict_join'] or item['strict_join'] != 820
            or len(item['semantic_controls']) != 7 or s['theorem'] != 'fork_origin::excludes_class'
            or s['original_honest_attempts'] != 1 or s['independent_continuations_given_same_state'] != 2
            or s['mass_bound'] != 'p^2 <= M*(kappa*p+eta)'
            or s['single_denominator'] != 'W*D' or s['ordered_pair_denominator'] != 'W*D^2'
            or s['physical_epoch_rewound'] is not False or s['ideal_issuer_granted_by_v1'] is not False
            or s['all_permitted_simulators_covered'] is not None or s['deployment_approval_rate'] is not None
            or s['single_and_fork_law_costs'] is not None or s['whole_application_epsilon'] is not None
            or s['temporal_origin_buckets'] != ['omitted preceding signing','post-draw pre-verification signing']
            or s['single_unmatched_origin_or_game_loss_charged'] is not True
            or s['pair_unmatched_comparison_or_game_loss_charged'] is not True
            or examples['tables_exhausted'] != 1024 or examples['same_statement']['compare'] != 12
            or examples['conditionally_fixed_nonce']['compare'] != 0 or examples['online_issuer_allowed']['outside'] != 4
            or examples['mixed_denominators']['single_total'] != 18 or examples['mixed_denominators']['pair_total'] != 108
            or examples['deployed_real_approval_rate'] is not None):
        raise ValueError('single challenge fork changed its histories, charged games or V1 scope')
    return {'proof_sha256': RECEIPTS[SINGLE_CHALLENGE_FORK],
            'approval_source_proof_sha256': RECEIPTS[APPROVAL_STATEMENT_REUSE],
            'binding_game_sha256': item['signing_game_model_sha256'], 'scope': s}


def selected_native_reference_approval(name, service, client, evidence):
    item = evidence[NATIVE_REFERENCE_APPROVAL]
    guard = item['root_guard']
    result = guard['result']
    parent = evidence[OBSERVED_CLIENT]
    measured_path = 'proof/measured-reference-offers/evidence.json'
    observer_path = 'proof/observer-reference-offers/evidence.json'
    parents = {p: RECEIPTS[p] for p in (CLIENT_APPROVAL, OBSERVED_CLIENT)}
    parents.update({p: gate.digest(gate.ROOT / p) for p in (measured_path, observer_path)})
    measured = json.loads((gate.ROOT / measured_path).read_bytes())['profiles'][name]
    selection = item['profiles'][name]
    artifact_keys = ('eif', 'service', 'trusted_client', 'model', 'kernel', 'pcrs',
                     'tokenizer_sha256', 'policy_sha256', 'deployment_sha256')
    scope = item['scope']
    observed = {'checked_trace_steps': 28, 'client_exit_status': 1, 'first_noise_bytes': 0, 'prompt_bytes_consumed': 0}
    if (item['schema'] != 'native-reference-approval-v1' or item['parents_sha256'] != parents
            or guard['parents_sha256'] != {CLIENT_APPROVAL: RECEIPTS[CLIENT_APPROVAL]}
            or guard['client_sha256'] != client or selection['trusted_client']['sha256'] != client
            or selection['service']['sha256'] != service or item['qemu_sha256'] != parent['qemu_sha256']
            or any(selection[k] != measured[k] for k in artifact_keys)
            or guard['checker_sha256'] != item['inputs_sha256']['proof/native-reference-approval/root_guard.py']
            or guard['embedded_root']['sha256'] != gate.digest(gate.ROOT / 'tee/nitro/aws-root.der')
            or guard['embedded_root']['bytes'] != 533 or result['all_first_mismatch_positions'] != 533
            or guard['solvers'] != ['Z3', 'Bitwuzla'] or len(guard['semantic_controls']) != 9
            or result['guarded_bundle_count'] != [1, 16] or result['root_reason'] != 2
            or result['later_acceptance_established'] is not False or result['live_attestation_checked'] is not False
            or selection['cpus'] != {cpu: observed for cpu in ('cortex-a53', 'max')}
            or item['guest_challenges_observed'] != 4
            or any(scope[k] is not True for k in ('local_signature_after_guest_challenge', 'original_embedded_aws_root',
                                                   'local_approval_during_observation'))
            or any(scope[k] is not False for k in ('successful_native_approval', 'live_attestation_checked', 'production_release'))):
        raise ValueError('native reference approval changed its release, trust anchor, observation or scope')
    return {'proof_sha256': RECEIPTS[NATIVE_REFERENCE_APPROVAL], 'policy_sha256': selection['policy_sha256'],
            'eif_sha256': selection['eif']['sha256'], 'checked_root_bytes': guard['embedded_root']['bytes'],
            'observed_cpus': sorted(selection['cpus']), 'scope': scope}


def selected_causal_ideal_submission(evidence):
    item = evidence[CAUSAL_IDEAL_SUBMISSION]
    peer = evidence[ISSUED_RESPONDER_FLIGHT]
    scope = item['scope']
    def exact(left, right):
        return json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True)
    if (item['schema'] != 'causal-ideal-submission/v1'
            or item['source_revision'] != 'a1f498b613e06506ae7b5ec694100de7141ed698'
            or item['parents_sha256'] != {'proof/ideal-attestation/dummy-client-evidence.json': '2e1c4d184486db3a3b67ab688ae29cabf51b4b243ddd9a3b3c11c12519f9e788', 'proof/ideal-attestation/dummy-epoch-evidence.json': 'dec4f8613445141cad3ff64ee0e63c622391efec8e29fafbd25e9f7406dd461e', 'proof/ideal-attestation/ideal_private_completion_evidence.json': 'abe0a8a3ce7312e1d4e8aebf29925ed482ce3244786643238d8c8db916e24a42'}
            or item['issued_responder_source_reference_sha256'] != RECEIPTS[ISSUED_RESPONDER_FLIGHT]
            or item['production_boundary_tree_sha256'] != peer['source_tree_sha256']
            or item['tools_sha256'] != peer['tools_sha256'] or item['rustc_sha256'] != peer['rustc_sha256']
            or item['erased_visibility'] != {'no evaluation from deferred state': 'E0599', 'no protected answer size accessor': 'E0616', 'no read proof from original Ready': 'E0599'}
            or not exact(item['strict_verus'], {'boundary': 707, 'inference': 419, 'joint_environment': 34, 'producer': 37, 'tokenizer_std_specs': 0})
            or set(item['semantic_controls']) != set(['accept_wrong_dummy', 'evaluate_wrong_length', 'ignore_address', 'invent_request_length', 'invoke_wrong_true_id', 'release_after_wrong_response_size', 'return_success_on_cut', 'substitute_post_wire_reply_count', 'subtract_wrong_header_overhead', 'withholding_matches_both_lengths', 'wrong_authenticated_length'])
            or not all(value is True for value in item['semantic_controls'].values())
            or not exact(item['wire_fixture'], {'application_bytes_delivered': 66560, 'oversized_post_read_reply_refused': 1, 'private_acknowledgements_used_for_feedback': 0, 'requests_without_read_capability': 6, 'same_limit_232_third_header_bytes': [0, 1], 'sessions': 26, 'successful_or_cut_read_then_feedback': 19})
            or item['header_examples'] != {'8':'00000021','232':'00000101','61440':'0000f019'}
            or not exact(scope, {'body_lengths_at_third_byte_deadline': [8, 232], 'callback_supplied_after_authenticated_request': True, 'crypto_hybrid_advantage': None, 'fair_independent_hidden_length_maximum_ideal_third_byte_pass': '1/2', 'first_model_invocation': 'Received::evaluate / original Owner::submit', 'ideal_same_issuer_or_protected_responder_access': None, 'physical_model_replayed': False, 'pre_model_additional_application_seals_on_receiver': 0, 'pre_model_application_opens_on_accepted_request': 1, 'profile': 'approved honest client after Connect; registered dummy responder', 'public_request_length_source': 'already published addressed request record allocation, body+9', 'public_response_length_source': 'already published addressed response record copy, body+10; or committed addressed response header, body+26', 'public_wire_length_reads_true_body': False, 'relay_or_native_leakage_law': None, 'release_requires_client_and_peer_flush_and_matching_held_size': True, 'response_length_auto_disclosed': False, 'selected_trusted_client_allocation_publicly_visible': None, 'v1_epsilon': None})):
        raise ValueError('causal ideal submission changed a public deadline, private gate or source binding')
    return {'proof_sha256': RECEIPTS[CAUSAL_IDEAL_SUBMISSION], 'scope': scope, 'wire_fixture': item['wire_fixture']}


def selected_native_request_queue(name, service, client, evidence):
    item = evidence[NATIVE_REQUEST_QUEUE]
    scope = item['scope']
    cases = item['cases_by_prompt_length']
    parents = (CAUSAL_IDEAL_SUBMISSION, COMMITTED_TCP_READER, NATIVE_CLIENT_RECORD_SITES, PAUSED_NATIVE_CLIENT)
    if (item['schema'] != 'native-request-queue-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != evidence[COMMITTED_TCP_READER]['images']
            or item['images'][name] != service or item['images']['client'] != client
            or item['native_tools_sha256'] != evidence[NATIVE_CLIENT_RECORD_SITES]['tools_sha256']
            or item['strict_tools_sha256'] != evidence[CAUSAL_IDEAL_SUBMISSION]['tools_sha256']
            or item['reference_request_limits'] != {'original': 16392, 'framed': 16392}
            or item['strict_obligations'] != 6 or len(item['semantic_controls']) != 3
            or item['cpus'] != ['cortex-a53', 'max'] or item['runs'] != 30
            or set(cases) != {'0', '222', '223', '224', '16384'}
            or scope['approved_body_range'] != [8, 16392]
            or scope['earliest_always_known_last_bucket_wire_count'] != 16388
            or any(scope[k] is not True for k in ('native_encoder_and_request_wrapper',
                    'single_request_since_drained_handshake', 'fully_arrived_premise_independently_required_for_general_exact_size'))
            or any(scope[k] is not False for k in ('trusted_client_registers_given_to_decider',
                    'relay_observes_client_send_completion', 'clock_and_other_leakage_coupled', 'live_approval'))
            or scope['deployment_probability'] is not None):
        raise ValueError('native request queue changed its proof, images or public observation boundary')
    for prompt, case in cases.items():
        third = (int(prompt) + 33) // 256
        early = case['pre_payload'][-1]
        late = case['late'][-1]
        if (early != {'site': 'two_bytes_read', 'relay_queued': 2, 'relay_consumed': 2, 'counts_only': 'wait'}
                or case['early'][0]['relay_third'] != third or late['relay_third'] != third
                or late['complete_arrival'] != str(third)
                or late['counts_only'] != ('64' if prompt == '16384' else 'wait')):
            raise ValueError('native request queue changed its measured prefix or length decision')
    return {'proof_sha256': RECEIPTS[NATIVE_REQUEST_QUEUE], 'native_runs': item['runs'],
            'body_range': scope['approved_body_range'], 'last_bucket_from_wire_bytes': 16388, 'scope': scope}


def selected_native_approval_clock(client, evidence):
    item = evidence[CLIENT_APPROVAL_CLOCK]
    guard = evidence[NATIVE_REFERENCE_APPROVAL]['root_guard']
    scoped = item['scope']
    native = item['result']
    calls = item['archived_time_queries']
    routes = {'vdso': [], 'syscall': [113], 'vdso_then_syscall': [113],
              'gettimeofday': [113, 169], 'vdso_then_gettimeofday': [113, 169]}
    parents = (CLIENT_APPROVAL, CLOCK_WINDOW, NATIVE_REFERENCE_APPROVAL)
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['client_sha256'] != client or guard['client_sha256'] != client
            or item['tools_sha256'] != guard['tools_sha256'] or item['linked']['NativeVerifier_now']['pc'] != '0x38faac'
            or native['clock_id'] != 0 or native['fallback_status_checked_by_musl'] is not False
            or native['nonnegative_approval_register'] != 'X25' or native['solvers'] != ['Z3', 'Bitwuzla']
            or set(item['routes']) != set(routes)
            or any(item['routes'][k][case]['next_pc'] != pc or item['routes'][k][case]['linux_syscalls'] != ids
                   for k, ids in routes.items() for case, pc in (('nonnegative', '0x382f68'), ('negative', '0x383458')))
            or calls['admitted_forwarding_positions'] != 54946 or calls['rejected_width'] != 331
            or calls['verifier_calls_observed'] != 12143066 or calls['recording_verifier'] is not True
            or scoped['normalized_successful_provider'] is not True or scoped['kernel_or_vdso_time_truth'] is not None
            or scoped['shared_nondecreasing_utc_required_for_capture_bracket'] is not True
            or scoped['successful_signed_approval_established'] is not False or scoped['live_attestation_checked'] is not False):
        raise ValueError('native approval clock changed its client, clock source, result or observation scope')
    return {'proof_sha256': RECEIPTS[CLIENT_APPROVAL_CLOCK], 'realtime_clock_id': native['clock_id'],
            'approval_seconds_register': native['nonnegative_approval_register'],
            'window_forwarding_positions_checked': calls['admitted_forwarding_positions'],
            'fallback_status_checked_by_musl': native['fallback_status_checked_by_musl'], 'scope': scoped}


def selected_request_header_source_view(evidence):
    item = evidence[REQUEST_HEADER_SOURCE_VIEW]
    parent = evidence[CAUSAL_IDEAL_SUBMISSION]
    def exact(left, right):
        return json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True)
    shared = ('tee/boundary/src/effects.rs', 'tee/boundary/src/offer.rs', 'tee/boundary/src/composition.rs',
              'assurance/security-experiment.md', 'tee/nitro/src/config.rs', 'tee/nitro/src/protocol.rs',
              'proof/ideal-attestation/joint_environment.rs')
    if (item['schema'] != 'request-header-source-view/v1'
            or item['parents_sha256'] != {CAUSAL_IDEAL_SUBMISSION: RECEIPTS[CAUSAL_IDEAL_SUBMISSION]}
            or item['production_boundary_tree_sha256'] != parent['production_boundary_tree_sha256']
            or item['tools_sha256'] != parent['tools_sha256'] or item['rustc_sha256'] != parent['rustc_sha256']
            or any(item['inputs_sha256'][p] != parent['inputs_sha256'][p] for p in shared)
            or not exact(item['strict_verus'], {'confined_boundary': 682, 'header_view': 36, 'joint_environment': 34})
            or not exact(item['semantic_controls'], {'claim fourth byte from high-byte bucket': 'assertion failed', 'count full payload at first header issue': 'postcondition not satisfied', 'credit an unanswered cut': 'postcondition not satisfied', 'ignore earlier public history': 'assertion failed', 'misclassify zero-progress boundary': 'postcondition not satisfied', 'remove a legitimate release class': 'postcondition not satisfied', 'send full bytes again after short write': 'assertion failed', 'skip header on an admitted frame': 'postcondition not satisfied', 'treat one tag byte as a body byte': 'postcondition not satisfied'})
            or not exact(item['vectors'], {'original_and_specialized_writer_pairs': 99, 'private_choices': 8192, 'range_and_cut_checks': 1228660, 'single_release_best_hits_by_cut': [8192, 8192, 8192, 256, 1], 'two_release_exact_third_byte_hits': 512}) or not exact(item['scope'], {'after': 'authenticated client Connect; original request seal succeeds', 'body_demand_requires_four_header_bytes': True, 'first_logical_demand': 4, 'native_timing_and_queue_law': None, 'nonreturn_fabricated': False, 'observed_header_cuts': [0, 1, 2, 3, 4], 'per_fixed_view_release_bound': 'min(8192,M*cap(k))/8192; cap=[8192,8192,8192,256,1]', 'private_delivery_assumed_equal': False, 'private_draw_bits': 13, 'recorded_raw_transfer_returns_only': True, 'returned_eligible_frame_has_first_demand': True, 'selected_max_encoded_request': 16392, 'trusted_client_allocation_visible_to_relay': None, 'universal_prior_traffic_length_event': None, 'v1_epsilon': None})):
        raise ValueError('request header source view changed a source demand, release range, test population or deployment assumption')
    return {'proof_sha256': RECEIPTS[REQUEST_HEADER_SOURCE_VIEW], 'parents_sha256': item['parents_sha256'],
            'scope': item['scope'], 'vectors': item['vectors']}


def selected_native_encoder_access(name, service, client, evidence):
    item = evidence[NATIVE_ENCODER_ACCESS]
    queue = evidence[NATIVE_REQUEST_QUEUE]
    parents = (NATIVE_REQUEST_QUEUE, REQUEST_HEADER_SOURCE_VIEW, NATIVE_REFERENCE_APPROVAL)
    scope = item['scope']
    if (item['schema'] != 'native-encoder-access-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != queue['images'] or item['images'][name] != service
            or item['images']['client'] != client or item['reference_request_limits'] != queue['reference_request_limits']
            or item['solver_tools_sha256'] != evidence[NATIVE_REFERENCE_APPROVAL]['root_guard']['tools_sha256']
            or any(item[k] != queue[k] for k in ('native_tools_sha256', 'strict_tools_sha256', 'cpus'))
            or item['linked']['protocol::encode_request']['sha256'] != queue['linked']['protocol::encode_request']['sha256']
            or item['linked']['memcpy']['sha256'] != 'c0734e8f428146fcf55f78b9ec07ae4634db888898fd0239c1f5376907318b3c'
            or len(item['machine_paths']) != 17 or item['strict_obligations'] != 4
            or len(item['native_controls']) != 3 or len(item['strict_controls']) != 3
            or item['rejected_partial_projections'] != 4 or item['sessions'] != 40 or len(item['cases']) != 20
            or scope['prompt_bytes'] != [0, 16384] or scope['observed_before_first_request_send'] is not True
            or any(scope[k] is not False for k in ('simulator_receives_register_values','coarse_location_always_suffices','live_approval'))
            or any(scope[k] is not None for k in ('deployed_client_view_delivered','native_distribution'))):
        raise ValueError('native encoder access changed the selected code, inputs or observation boundary')
    for n, row in item['cases'].items():
        if (row['predicted_header'] != (int(n)+33).to_bytes(4,'big').hex()
                or row['earlier_relay_queued'] != 0 or row['before_send_relay_queued'] != 0
                or (n in queue['cases_by_prompt_length'] and row['request_sha256'] != queue['cases_by_prompt_length'][n]['wire_sha256'])):
            raise ValueError('native encoder access prediction differs from the linked request')
    return {'proof_sha256': RECEIPTS[NATIVE_ENCODER_ACCESS], 'native_runs': item['sessions'], 'scope': scope}


def selected_native_attestation_time(client, evidence):
    record = evidence[NATIVE_ATTESTATION_TIME]
    sampled = evidence[CLIENT_APPROVAL_CLOCK]
    parent_sample = evidence[CLOCK_WINDOW]['immutable_aws_replay']
    limits = record['result']
    observed = record['historical']
    scope = record['scope']
    parents = (CLIENT_APPROVAL, CLIENT_APPROVAL_CLOCK, CLIENT_CERTIFICATES, CLOCK_WINDOW)
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(ev['client_sha256'] != client for ev in (record, sampled, evidence[CLIENT_CERTIFICATES]))
            or sampled['result']['nonnegative_approval_register'] != 'X25'
            or record['linked']['path_verify']['pc'] != '0x389894'
            or set(record['date_gates']) != {'first_ca', 'intermediate', 'leaf'}
            or any(set(cuts) != {'before', 'in_range', 'after'} for cuts in record['date_gates'].values())
            or limits != {'Time_reason': 4, 'future_ms_inclusive': 30000, 'past_ms_inclusive': 300000,
                          'rejected_zero': True, 'seconds_limit': (2**64-1)//1000,
                          'separate_leaf': True, 'supported_ca_counts': [1, 16]}
            or record['integer_intersection']['supported_ca_counts'] != list(range(1, 17))
            or observed['sample_sha256'] != parent_sample['document_sha256']
            or observed['timestamp_ms'] != parent_sample['timestamp_ms']
            or observed['inclusive_path_window'] != parent_sample['inclusive_path_window']
            or observed['combined_temporal_window'] != parent_sample['intersection_seconds']
            or observed['application_document_status'] != 'Document'
            or observed['evaluated_seconds_per_cpu'] != 34 or set(observed['cpus']) != {'max', 'cortex-a53'}
            or any(c['accepted_public_signing_key'] != 5 or c['original_time_rejections'] != 29
                   for c in observed['cpus'].values())
            or scope['exact_reached_time_predicates'] is not True
            or scope['stable_saved_verification_time_required'] is not True
            or scope['parsed_claim_and_profile_outputs'] is not True
            or scope['truth_of_UTC'] is not None or scope['production_release'] is not False
            or scope['live_attestation_checked'] is not False or scope['signature_or_policy_implied_by_time'] is not False):
        raise ValueError('native attestation time uses different code, historical evidence, or temporal scope')
    return {'proof_sha256': RECEIPTS[NATIVE_ATTESTATION_TIME], 'future_ms_inclusive': limits['future_ms_inclusive'],
            'past_ms_inclusive': limits['past_ms_inclusive'], 'historical_temporal_window': observed['combined_temporal_window'],
            'historical_path_seconds_per_cpu': observed['evaluated_seconds_per_cpu'],
            'historical_service_document_result': observed['application_document_status'], 'scope': scope}


def selected_stopped_private_receipt_header(name, service, client, evidence):
    item = evidence[STOPPED_PRIVATE_RECEIPT_HEADER]
    header = evidence[REQUEST_HEADER_SOURCE_VIEW]
    receipt = evidence[FORWARDED_OFFER_RECEIPT]
    parents = (REQUEST_HEADER_SOURCE_VIEW, FORWARDED_OFFER_RECEIPT)
    def exact(actual, expected):
        return json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True)
    if (item['schema'] != 'stopped-private-receipt-header/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != receipt['images'] or item['images'][name] != service
            or item['images']['client'] != client
            or item['production_boundary_tree_sha256'] != header['production_boundary_tree_sha256']
            or item['production_boundary_tree_sha256'] != receipt['production_tree_sha256']
            or item['tools_sha256'] != header['tools_sha256'] or item['tools_sha256'] != receipt['tools_sha256']
            or item['rustc_sha256'] != header['rustc_sha256']
            or item['staged_writer_sha256'] != header['staged_writer_sha256']
            or item['game_sha256'] != receipt['shared_bit_game_sha256']
            or item['receipt_query_expression_sha256'] != receipt['receipt_query_expression_sha256']
            or not exact(item['scope'], {'body_bits': 13, 'bound': 'min(reach, reached header capacity, credited exceptional cells outside earlier-key bank + summed 2*m*C)', 'deployment_rates': None, 'header_checkpoint': 'a common reached 88-byte prefix, then one named public update', 'header_widths': [0, 1, 2, 3, 4], 'independence_of_two_test_events_required': False, 'length_family': [231, 8422], 'origin': 'same stopped occurrence and reached terminal 13-field receipt; else charge residual', 'private_length_or_verdict_sent_as_signal': False, 'production_release_range': None, 'receipt_base': 153, 'reference_owner_and_projection_required': True, 'same_advance_and_continuation': True, 'same_real_reach_or_marginal_required': False, 'test': 'latched directed request header AND private terminal receipt threshold', 'theorem': 'experiment::both_worlds', 'uniform_after_each_reached_fork': True, 'universal_v1_impossibility': False, 'v1_epsilon': None, 'zero_vote_for_stopped_before_draw': True}) or not exact(item['strict_verus'], {'forwarded_client': 716, 'joint_environment': 34, 'stopped_private_test': 65})
            or not exact(item['semantic_controls'], {'cap_both_by_intersection_only': 'population::conditioned', 'discard_stopped_denominator': 'population::inner_bound', 'forget_early_release': 'observer::ideal_cut', 'renormalize_real_on_pass': 'experiment::real_normalized', 'retroactive_header': 'observer::one_execution', 'short_receipt_credit': 'observer::private_exchange', 'waive_deadline_in_observer': 'tester::verdict', 'waive_later_sender': 'population::covers', 'waive_unassociated_completion': 'population::covers'}) or not exact(item['vectors'], {'compiled_observer': 'header [8192, 8192, 8192, 256, 1]; joint [4096, 4096, 4096, 128, 1]; incomplete 32768; below 40960', 'ideal_rate': '251/163840', 'illustrative_five_scalar_population': {'bank_headers': 256, 'both': 251, 'headers': 2304, 'mass': 163840, 'reached': 73728, 'residual': 123}, 'real_rate': '2/7', 'signed_gap_lower': '325027/1146880', 'two_equal_marginals_possible_intersections': [1, 0]})):
        raise ValueError('stopped private observer changed its client, stage, game, population, private threshold or scope')
    return {'proof_sha256': RECEIPTS[STOPPED_PRIVATE_RECEIPT_HEADER], 'parents_sha256': item['parents_sha256'],
            'client_sha256': client, 'service_sha256': service, 'game_sha256': item['game_sha256'],
            'receipt_query_expression_sha256': item['receipt_query_expression_sha256'],
            'scope': item['scope'], 'vectors': item['vectors']}


def selected_encoder_header_resolution(name, service, client, evidence):
    item = evidence[ENCODER_HEADER_RESOLUTION]
    native = evidence[NATIVE_ENCODER_ACCESS]
    scope = item['scope']
    parents = (NATIVE_ENCODER_ACCESS, REQUEST_HEADER_SOURCE_VIEW)
    expected = {'1': ([8192,8192],8192), '64': ([7417,7975],129), '4096': ([519,768],3)}
    if (item['schema'] != 'encoder-header-resolution-v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != native['images'] or item['images'][name] != service
            or item['images']['client'] != client or item['tools_sha256'] != native['strict_tools_sha256']
            or item['strict_obligations'] != 11 or len(item['semantic_controls']) != 5
            or scope['private_choice_count'] != 8192 or scope['private_prompt_bytes'] != [223,8414]
            or scope['base_alignment'] != 16 or scope['granularities'] != [1,64,4096]
            or any(scope[k] is not True for k in ('independent_base_required','known_base_residue',
                    'all_aligned_residues','one_four_byte_guess_attains_both_optima'))
            or scope['timing_or_other_auxiliary_information_included'] is not False
            or scope['live_attestation'] is not False
            or scope['deployment_projection'] is not None or scope['deployment_probability'] is not None
            or set(item['summary']) != set(expected) or set(item['residues']) != set(expected)):
        raise ValueError('encoder header resolution changed its selected calibration or scope')
    for key,(observed,full) in expected.items():
        rows = item['residues'][key]
        third = [r['third_hits'] for r in rows]
        if ([r['residue'] for r in rows] != list(range(0,int(key),16))
                or [min(third),max(third)] != observed
                or third[0] != {'1':8192,'64':7479,'4096':727}[key]
                or any(r['full_hits'] != full or r['distinct_releases'] != full for r in rows)
                or item['summary'][key] != {'third_hits':observed, 'full_hits':[full,full], 'distinct_releases':[full,full]}):
            raise ValueError('encoder header resolution changed its per-residue scores')
    return {'proof_sha256':RECEIPTS[ENCODER_HEADER_RESOLUTION],'summary':item['summary'],'scope':scope}


def selected_client_buffer_lifetime(name, service, client, evidence):
    item = evidence[CLIENT_BUFFER_LIFETIME]
    queue = evidence[NATIVE_REQUEST_QUEUE]
    receipt = evidence[FORWARDED_OFFER_RECEIPT]
    header = evidence[REQUEST_HEADER_SOURCE_VIEW]
    parents = (NATIVE_REQUEST_QUEUE, FORWARDED_OFFER_RECEIPT, REQUEST_HEADER_SOURCE_VIEW)
    scope = item['scope']
    traces = item['synthetic_owner_traces']
    controls = ('credit_a_pending_destructor', 'clear_one_past_the_prefix', 'forgive_the_returned_owner',
                'omit_a_live_record_byte')
    if (item['schema'] != 'client-buffer-lifetime/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != queue['images'] or item['images'] != receipt['images']
            or item['images'][name] != service or item['images']['client'] != client
            or item['tools_sha256'] != queue['strict_tools_sha256'] or item['rustc_sha256'] != header['rustc_sha256']
            or any(item['inputs_sha256'][p] != header['inputs_sha256'][p] for p in
                   ('tee/nitro/src/bin/client.rs','tee/nitro/src/protocol.rs','tee/boundary/src/effects.rs',
                    'tee/boundary/src/records.rs','tee/nitro/src/config.rs','tee/Cargo.lock'))
            or item['zeroize_crate_sha256'] != 'b97154e67e32c85465826e8bcc1c59429aaaf107c1e4a9e53c8d8ccd5eff88d0'
            or item['strict_obligations'] != 14 or item['strict_controls'] != list(controls)
            or item['rust_ownership_controls'] != {'negative_use_after_move':'E0382','negative_escape_borrow':'E0515'}
            or len(traces) != scope['source_scenarios'] or scope['source_scenarios'] != 16
            or (item['stopped_prefixes'],item['pending_destructor_cuts'],item['moved_result_cuts']) != (210,60,56)
            or scope['maximum_encoded_request'] != queue['reference_request_limits'][name]
            or scope['maximum_response_body'] != 61440
            or scope['logical_owners'] != ['read_prompt','encoded_request','request_record','response_workspace','returned_response']
            or any(scope[k] is not True for k in ('credit_requires_returned_drop','response_move_preserves_due_bytes',
                    'partial_clear_counts_completed_prefix_only','models_ordinary_returning_control_flow'))
            or any(scope[k] is not False for k in ('peak_is_actual_allocated_capacity','includes_other_copies'))
            or any(scope[k] is not None for k in ('cleanup_after_abrupt_stop','native_erase_refinement','platform_disposal'))):
        raise ValueError('client buffer lifetime selects different sources, ownership, or termination assumptions')
    move_suffix = ['m4','b3','f3','b2','f2','b1','f1','o4','b4','f4']
    if (item['maximum_declared_owner_bytes'] != 155693 or traces['Success/16384/61440']['peak_declared_owner_bytes'] != 155693
            or any(traces[k]['events'][-10:] != move_suffix for k in
                   ('Success/16384/61440','OutputError/16/32','Cancelled/16/32','Rejected/16/32','Failed/16/32'))
            or traces['EffectError/16/32']['events'][-6:] != ['b3','f3','b2','f2','b1','f1']
            or traces['InvalidCode/16/32']['events'][-8:] != ['b4','f4','b3','f3','b2','f2','b1','f1']):
        raise ValueError('client buffer lifetime changes the observed cleanup or peak')
    return {'proof_sha256': RECEIPTS[CLIENT_BUFFER_LIFETIME], 'scope': scope,
            'maximum_declared_owner_bytes': item['maximum_declared_owner_bytes'], 'stopped_prefixes': item['stopped_prefixes']}


def selected_causal_issued_application(name, service, client, evidence):
    item = evidence[CAUSAL_ISSUED_APPLICATION]
    live = evidence[TRANSPARENT_ISSUED_SERVICE]
    observer = evidence[STOPPED_PRIVATE_RECEIPT_HEADER]
    access = evidence[NATIVE_ENCODER_ACCESS]
    parents = (TRANSPARENT_ISSUED_SERVICE, STOPPED_PRIVATE_RECEIPT_HEADER, NATIVE_ENCODER_ACCESS, REQUEST_HEADER_SOURCE_VIEW)
    def exact(x, y):
        return json.dumps(x, sort_keys=True) == json.dumps(y, sort_keys=True)
    if (item['schema'] != 'causal-issued-application/v1'
            or item['parents_sha256'] != {key: RECEIPTS[key] for key in parents}
            or item['images'] != live['images'] or item['images'] != observer['images']
            or item['images'] != access['images'] or item['images'][name] != service or item['images']['client'] != client
            or item['production_tree_sha256'] != live['production_tree_sha256']
            or item['production_tree_sha256'] != observer['production_boundary_tree_sha256']
            or item['receipt_game_sha256'] != observer['game_sha256']
            or item['receipt_query_expression_sha256'] != observer['receipt_query_expression_sha256']
            or item['tools_sha256'] != observer['tools_sha256'] or item['tools_sha256'] != live['tools_sha256']
            or item['rustc_sha256'] != live['rustc_sha256']
            or item['inputs_sha256']['proof/native-encoder-access/decode.rs'] != access['inputs_sha256']['proof/native-encoder-access/decode.rs']
            or item['inputs_sha256']['proof/stopped-private-receipt-header/tester.rs'] != observer['inputs_sha256']['proof/stopped-private-receipt-header/tester.rs']
            or item['inputs_sha256']['proof/transparent-issued-service/port.rs'] != live['inputs_sha256']['proof/transparent-issued-service/port.rs']
            or item['staged_sha256']['transparent_origin.rs'] != live['staged_sha256']['transparent_origin.rs']
            or item['staged_sha256']['transparent_driver.rs'] != live['staged_sha256']['transparent_driver.rs']
            or not exact(item['strict_no_cheating'], 859) or not exact(item['semantic_controls'], {'discard_uncovered_ticket': 'issued_worlds::coupled', 'forward_without_complete_header': 'header::forward', 'lose_early_checkpoint_byte': 'issued_experiment::private_vote', 'release_on_failed_receipt_flush': 'private_peer::receive', 'rewind_partial_header': 'header::emit', 'run_despite_stop': 'issued_experiment::resume', 'take_foreign_encoder_edge': 'header::begin', 'waive_actual_ciphertext_read': 'bridge::application_posted'})
            or not exact(item['role_controls'], {'awaiting_private_transport': 'E0616', 'ready_consumed_once': 'E0382', 'ready_private_packet': 'E0616'}) or not exact(item['scope'], {'client_delivery': 'original successful private response open followed by complete digest-frame flush', 'client_flush_failure_implies_no_private_delivery': True, 'client_receipt_hashes_on_completion': 1, 'coupled_projection': 'early client cut, client stream, server response frame, private recipient and complete record', 'default_ideal_live_responder': None, 'deployment_probability': None, 'extra_resources': ['authorized protected client submission', 'retained legitimate service', 'owner-matched timely exact Access', 'paired finite-law realization'], 'forwarding': 'same public posted request compared before original protected handler', 'handler_calls_on_completion': 1, 'header_api': 'only an owner seal-ready grant and previously attributed encoder accesses', 'header_stop': 'after returned quota 0..4 before public ciphertext supplied', 'private_value_exposed_to_public_participant': False, 'public_client_bytes_after_prelude': 'encoded body length + 65', 'residual': 'arbitrary other observations or missing alignment charged once per paired ticket', 'response_bytes': '4 + genuine response ciphertext length', 'scope': 'one post-handshake addressed application exchange', 'selected_field_equality': 'two directional reached open/seal identities and reciprocal first-use keys', 'v1_demand_timing_match': None, 'v1_epsilon': None}) or not exact(item['ordinary'], {'chosen_bits': [0, 1, 255, 256, 8191], 'cuts': [0, 1, 2, 3, 4], 'non_nitro_test_platform': 'public-unit-fixture', 'repeats': 2, 'resolved_registry_sha256': 'b22723e1b760f5a15df8b27a87509e45000ee7217b4f15933307f2423c1cfce8', 'summary': '25 private deliveries; 25 stopped checkpoints; 1 short header; 1 mismatched read; 1 counted receipt with failed flush; 0 Nitro attestations'})):
        raise ValueError('causal issued application changed a participant, private delivery, receipt, observation or resource assumption')
    return {'proof_sha256': RECEIPTS[CAUSAL_ISSUED_APPLICATION], 'parents_sha256': item['parents_sha256'],
            'client_sha256': client, 'service_sha256': service, 'scope': item['scope'], 'ordinary': item['ordinary'],
            'receipt_query_expression_sha256': item['receipt_query_expression_sha256']}


def selected_issued_model_handler(name, service, client, evidence):
    item = evidence[ISSUED_MODEL_HANDLER]
    issued = evidence[TRANSPARENT_ISSUED_SERVICE]
    native = evidence[APPLICATION]
    replay = evidence[RECEIPT_INTERRUPTION_REPLAY]
    parents = {key: RECEIPTS[key] for key in (TRANSPARENT_ISSUED_SERVICE, APPLICATION, RECEIPT_INTERRUPTION_REPLAY, CAUSAL_ISSUED_APPLICATION)}
    if (item['schema'] != 'issued-model-handler-v1' or item['parents_sha256'] != parents
            or item['images'] != evidence[CAUSAL_ISSUED_APPLICATION]['images'] or item['images'] != issued['images'] or (service, client) != (item['images'][name], item['images']['client'])
            or native['images'][name]['elf_sha256'] != service or item['model'] != native['common_native_results']['model_fixture']
            or item['model'] != replay['model'] or item['tools_sha256'] != native['tools_sha256']
            or item['tools_sha256'] != issued['tools_sha256'] or item['rustc_sha256'] != issued['rustc_sha256']
            or item['strict_no_cheating'] != {'confined_boundary': 859, 'confined_inference': 521, 'confined_producer': 28}
            or json.dumps(item['scope'], sort_keys=True) != json.dumps({'deployment_probability': None,
                 'entry': 'confined_producer::issued_model::run_model',
                 'ideal_responder_granted_by_v1': False,
                 'native_agreement': 'same opened input, packed BF16 weights, captured model trace, workspace '
                                     'shape and successful status',
                 'native_hardware_attestations': 0,
                 'output_capacity': 'proved from the real handler output slice and retained in the sealed call',
                 'paired_bound': 'any finite weighted supplied joint execution; uncovered mass includes status, '
                                 'key or schedule mismatch',
                 'physical_disposal_proved': False,
                 'private_delivery': 'resume_model returns the same sealed result to the honest peer on '
                                     'reciprocal reached keys and first-use AEAD correctness',
                 'protected_entry': 'transparent_driver::run',
                 'public_projection': 'addressed stopped request prefix, forwarded request and flushed receipt',
                 'real_and_ideal_marginal_laws_constructed': False,
                 'receipt_outcomes': ['matched', 'stopped before receipt', 'refused receipt'],
                 'whole_native_execution_proved': False}, sort_keys=True)
            or json.dumps(item['ordinary'], sort_keys=True) != json.dumps({'accepted_attestations': 0,
                 'cases': ['Success 3 175 20',
                           'Rejected 3 175 10',
                           'Cancelled 3 175 10',
                           'StopBeforeRequest 2 88 0',
                           'StopBeforeReceipt 3 139 20',
                           'ShortReceipt 3 174 20'],
                 'fixture_opt_level': 1,
                 'model_loads': 1,
                 'network_connections': 0,
                 'production_workspace_allocations': 1,
                 'reference_crypto': 'pinned Snow, public fixture coins',
                 'reference_prompt': 'What is 2 + 2?',
                 'successful_body': '2 + 2 = 4.',
                 'tokens': 8}, sort_keys=True)
            or item['semantic_controls'] != {'assume_matching_receipt_on_stop': 'run_model',
                 'discard_completion_status': 'native_agreement',
                 'ignore_distinct_private_statuses': 'same_model_observation',
                 'omit_uncovered_weight': 'model_observer_bound',
                 'substitute_ciphertext': 'specialize',
                 'substitute_private_answer': 'private_native_agreement',
                 'wrong_plaintext_id': 'native_agreement'}):
        raise ValueError('issued model handler changes its live call, selected model, result, toolchain or scope')
    return {'proof_sha256': RECEIPTS[ISSUED_MODEL_HANDLER], 'service_sha256': service, 'client_sha256': client,
            'model': item['model'], 'scope': item['scope'], 'parents_sha256': parents}


def selected_native_client_buffer_wipe(name, service, client, evidence):
    item = evidence[NATIVE_CLIENT_BUFFER_WIPE]
    owners = evidence[CLIENT_BUFFER_LIFETIME]
    parents = (CLIENT_BUFFER_LIFETIME,NATIVE_ENCODER_ACCESS)
    linked = item['linked']
    scope = item['scope']
    calls = linked['direct_calls']
    labels = {'prompt_after_encode':(0x38aa80,0x389194),'body_after_request':(0x38aacc,0x389194),
              'response_output_error':(0x38ab10,0x389578),'prompt_at_error':(0x38ab34,0x389194),
              'body_request_error':(0x38ab70,0x389194),'response_output_ok':(0x38ab8c,0x389578)}
    expected = {'CLIENT_WIPE_PREFIX','CLIENT_INITIALIZED_PASS','CLIENT_CAPACITY_PASS','CLIENT_DROP_LOAD',
                'CLIENT_DROP_RESET','CLIENT_EXACT_STORE','CLIENT_VEC_HANDOFF','CLIENT_RESPONSE_HANDOFF',
                'CLIENT_VEC_COMPLETE','CLIENT_RESPONSE_COMPLETE'} | {'CLIENT_CALL_'+k.upper() for k in labels}
    if (item['schema'] != 'native-client-buffer-wipe/v1' or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != owners['images'] or item['images'] != evidence[NATIVE_ENCODER_ACCESS]['images']
            or item['images'][name] != service or item['images']['client'] != client
            or item['hol_core_sha256'] != {'hol_lib.a':'02fbab3702527d981840dc67170ae1e8689942962d03a9c1cf2d87af9f38322b',
                    'hol_lib.cmi':'b7f42e9f86d628c2e83aa6ebdd0e5b111245e8b3c040fd7ec0c5876819c07d98',
                    'hol_lib.cmxa':'47a7a1e89d41834fe90cbfe85d04a85329e82d896922079883ea4df70b79e599'}
            or item['stock_arm_model_sha256'] != 'b8957eaeaa8b90df3659253f62bac7c48f056cfa118cf5195fc81c65bbeeba44'
            or set(item['statement_sha256']) != expected or item['negative_postconditions'] != ['nonzero_store','past_deallocator_entry']
            or any(item['inputs_sha256'][p] != owners['inputs_sha256'][p] for p in
                   ('tee/src/channel.rs','tee/src/memory.rs','tee/nitro/src/protocol.rs','tee/nitro/src/bin/client.rs','tee/Cargo.lock'))
            or linked['main'] != 0x38a354 or linked['deallocator'] != 0x38b0c8
            or {k:(v['entry'],v['bytes']) for k,v in linked['destructors'].items()} !=
               {'vector':(0x389194,80),'response':(0x389578,80)}
            or {k:(v['pc'],v['target']) for k,v in calls.items()} != labels
            or linked['architectural_write_offsets'] != {'initialized_pass_byte':20,'descriptor_length_reset':36,'capacity_pass_byte':60}
            or scope['direct_call_transfers'] != 6 or scope['first_pass'] != 'initialized length bytes'
            or scope['second_pass'] != 'all capacity bytes after clearing length'
            or scope['positive_capacity_cut'] != 'entry to __rust_dealloc' or scope['zero_capacity_cut'] != 'original caller link'
            or any(scope[k] is not True for k in ('valid_descriptor_required','disjoint_code_descriptor_and_allocation',
                                                   'ordinary_destructor_whole_entry'))
            or any(scope[k] is not None for k in ('runtime_reachability_and_valid_descriptor_at_each_call','inlined_protocol_cleanup',
                                                    'deallocator_behavior','cleanup_after_nonreturn','physical_disposal'))
            or scope['hardware_memory_barrier_claim'] is not False):
        raise ValueError('native client buffer wipe changes a selected destructor, call target, or proved return boundary')
    return {'proof_sha256':RECEIPTS[NATIVE_CLIENT_BUFFER_WIPE],'closed_hol_theorems':len(expected),
            'direct_calls':len(calls),'scope':scope}


def selected_interleaved_issued_application(name, service, client, evidence):
    item = evidence[INTERLEAVED_ISSUED_APPLICATION]
    model = evidence[ISSUED_MODEL_HANDLER]
    causal = evidence[CAUSAL_ISSUED_APPLICATION]
    relay = evidence[MULTIPLEXED_RELAY]
    joint = evidence[OBSERVER_ENVIRONMENT]
    parents = (ISSUED_MODEL_HANDLER, CAUSAL_ISSUED_APPLICATION, MULTIPLEXED_RELAY, OBSERVER_ENVIRONMENT)
    expected = {key: RECEIPTS[key] for key in parents}
    child = item["inputs_sha256"]
    def exact(a, b):
        return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)
    if (item["schema"] != "interleaved-issued-application/v1" or item["parents_sha256"] != expected
            or item["images"] != model["images"] or item["images"] != causal["images"]
            or (item["images"][name], item["images"]["client"]) != (service, client)
            or item["tools_sha256"] != model["tools_sha256"] or item["tools_sha256"] != causal["tools_sha256"]
            or item["rustc_sha256"] != model["rustc_sha256"] or item["rustc_sha256"] != causal["rustc_sha256"]
            or item["model"] != model["model"] or not exact(item["imported_strict_no_cheating"], model["strict_no_cheating"])
            or child["proof/issued-model-handler/model.rs"] != model["inputs_sha256"]["proof/issued-model-handler/model.rs"]
            or child["proof/causal-issued-application/vectors.rs"] != causal["inputs_sha256"]["proof/causal-issued-application/vectors.rs"]
            or child["proof/multiplexed-session-relay/relay.rs"] != relay["inputs_sha256"]["proof/multiplexed-session-relay/relay.rs"]
            or any(child[key] != joint["inputs_sha256"][key] for key in ("proof/ideal-attestation/joint_environment.rs",
                       "tee/boundary/src/finite_oracle.rs", "proof/ideal-attestation/joint_routing.rs"))
            or any(item["staged_sha256"][key] != child["proof/interleaved-issued-application/" + key]
                   for key in ("dispatch.rs", "endpoint.rs", "history.rs", "physical.rs"))
            or not all(exact(item[key], value) for key, value in {'scope': {'actual_endpoint_calls': ['issued_experiment::checkpoint', 'issued_experiment::resume'], 'deployment_probability': None, 'first_uncovered_ticket_charged_once': True, 'grouping_or_timing_equality': None, 'joint_theorem': 'history::interleaved_model', 'native_scheduler_or_socket_law': None, 'one_checkpoint_and_resume_or_stop_per_established_entry': True, 'private_environment_feedback': True, 'private_observation': 'original authorized record at the registered address', 'public_observation': 'selected address and directional byte increments per activation', 'requires_correct_unique_registration': True, 'requires_genuine_partial_effects_and_population_marginals': True, 'retains_affine_owner_and_generation': True, 'shared_host_history_and_explicit_signal': True, 'v1_protected_sender_and_issuer_access': None}, 'ordinary': {'header_cuts': [2, 3], 'logical_addresses': [[0, 7], [1, 5]], 'prelude_and_fixture_sha256': 'fde21d7a152ec51cdb32489906145d30bf01072c00c17eb5fc2573d853970d71', 'protected_owners': [19, 23], 'repetitions': 2, 'result': '3 schedules; 6 checkpoints; 4 private records; 1 stopped session; 1 failed receipt flush; 15 quiet turns; all addressed FIFO bytes matched', 'slot_one_finishes_first': True, 'test_only_non_nitro_policy': True}, 'marginal_counterexample': {'each_owner_one_votes': 1, 'joint_equal_votes': [2, 0], 'tickets_per_arm': 2}, 'strict_no_cheating': 81, 'semantic_controls': {'consume_another_session': {'checked_module': 'dispatch', 'diagnostic': 'postcondition not satisfied'}, 'deliver_to_another_incarnation': {'checked_module': 'physical', 'diagnostic': 'postcondition not satisfied'}, 'discard_real_fifo_prefix': {'checked_module': 'physical', 'diagnostic': 'postcondition not satisfied'}, 'erase_the_first_uncovered_step': {'checked_module': 'history', 'diagnostic': 'precondition not satisfied'}, 'resume_despite_stop': {'checked_module': 'endpoint', 'diagnostic': 'postcondition not satisfied'}, 'reuse_a_stale_incarnation': {'checked_module': 'endpoint', 'diagnostic': 'postcondition not satisfied'}, 'zero_the_residual_ticket': {'checked_module': 'history', 'diagnostic': 'precondition not satisfied'}}}.items())):
        raise ValueError("interleaved issued application changed a participant, return, model, metric or marginal condition")
    return {"proof_sha256": RECEIPTS[INTERLEAVED_ISSUED_APPLICATION], "parents_sha256": expected,
            "client_sha256": client, "service_sha256": service, "scope": item["scope"],
            "ordinary": item["ordinary"], "marginal_counterexample": item["marginal_counterexample"]}


def selected_returned_header_bank(name, service, client, evidence):
    item = evidence[RETURNED_HEADER_BANK]
    header = evidence[ISSUED_HEADER_TRANSFER]
    bank = evidence[INTERLEAVED_ISSUED_APPLICATION]
    parents = {path: RECEIPTS[path] for path in (ISSUED_HEADER_TRANSFER, INTERLEAVED_ISSUED_APPLICATION)}
    expected_scope = {'address': 'registered index and generation; the addressed Entry supplies its owner, '
                'service, private peer, packet and writer',
     'entry': 'Lane::open(Entry::Fresh) -> Session::open -> Session::advance -> '
              'Session::checkpoint -> original Cursor::Held -> Entry::turn(Finish)',
     'finish': 'original bank method and original issued application Resume; original private '
               'delivery and receipt premises',
     'full_joint_trace_law_proved': False,
     'handoff': 'exact writer and recorder values and identical mounted assets; no new IO, '
                'public decision or caller-selected quota',
     'header_source': 'all previous returned calls concatenated in order equal the old '
                      'abstract checkpoint row for that owner',
     'live_hardware_attestations': 0,
     'model_math_reverified': False,
     'observer_scope': 'per-owner grouping only; individual raw returns can interleave across '
                       'owners and inform later choices',
     'requires_faithful_registration_and_io': True,
     'shared_law_residual_discharged': False,
     'siblings': 'all nontarget lanes equal before and after; stale generation, out-of-range '
                 'and duplicate installs cannot consume a ticket',
     'terminal_header_failure': 'returns original updated writer and recorder; no Held cell '
                                'or service continuation'}
    expected_ordinary = {'compiled_fixture_sha256': 'be402ec6035874d564cc55afd839f420ab270ea02945e317bf41765098a603b4',
     'external_connections': 0,
     'finish_order': [23, 19],
     'fixture_templates_sha256': 'a299fb3795eba7be19982c8dc43b64f964c4819397dbc095fbc1cc7c9e984c7c',
     'installed_prefix_bytes_by_owner': {'19': 2, '23': 3},
     'new_physical_output_on_install': 0,
     'protected_owners': [19, 23],
     'registered_addresses': [[0, 7], [1, 5]],
     'repeat_runs': 2,
     'schedules': 2,
     'stopped_after_peer_reply': 1,
     'successful_private_records_per_repeat': 3,
     'terminal_raw_returns': ['Progress(0)', 'Failed', 'Progress(4)'],
     'trust': 'named non-Nitro fixture; no hardware evidence'}
    copied = ['dispatch.rs', 'endpoint.rs', 'joint.rs', 'joint_routing.rs', 'finite_oracle.rs', 'relay.rs', 'physical.rs']
    stage = item['staged_sha256']
    if (item['schema'] != 'returned-header-bank-v1' or item['parents_sha256'] != parents
            or item['images'] != header['images'] or item['images'] != bank['images']
            or item['images'][name] != service or item['images']['client'] != client
            or item['tools_sha256'] != header['tools_sha256'] or item['tools_sha256'] != bank['tools_sha256']
            or item['rustc_sha256'] != header['rustc_sha256'] or item['rustc_sha256'] != bank['rustc_sha256']
            or item['production_tree_sha256'] != header['production_tree_sha256']
            or item['header_parent_modules'] != len(header['staged_sha256'])
            or item['bank_parent_modules'] != len(bank['staged_sha256']) or item['bank_modules_used'] != copied
            or any(stage.get(k) != h for k, h in header['staged_sha256'].items() if k != 'lib.rs')
            or any(stage.get(k) != bank['staged_sha256'][k] for k in copied if k != 'endpoint.rs')
            or stage['returned_journal.rs'] != item['inputs_sha256']['proof/returned-header-bank/journal.rs']
            or item['strict_no_cheating'] != 975 or len(item['semantic_controls']) != 6
            or len(item['rust_visibility_controls']) != 3
            or json.dumps(item['scope'], sort_keys=True) != json.dumps(expected_scope, sort_keys=True)
            or json.dumps(item['ordinary'], sort_keys=True) != json.dumps(expected_ordinary, sort_keys=True)):
        raise ValueError('returned header bank changes its original slot, writer, returned prefix, or observation scope')
    return {'proof_sha256': RECEIPTS[RETURNED_HEADER_BANK], 'service_sha256': service, 'client_sha256': client,
            'parents_sha256': parents, 'scope': item['scope']}


def selected_issued_header_transfer(name, service, client, evidence):
    item = evidence[ISSUED_HEADER_TRANSFER]
    app = evidence[CAUSAL_ISSUED_APPLICATION]
    source = evidence[REQUEST_HEADER_SOURCE_VIEW]
    native = evidence[CLIENT_HANDOFF]
    parents = (CAUSAL_ISSUED_APPLICATION, REQUEST_HEADER_SOURCE_VIEW, CLIENT_HANDOFF)
    def commitment(value):
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    cuts = {k: v for k, v in native['cuts'].items() if k.startswith('request_header/')}
    entries = {k: native['cuts']['request/' + k] for k in ('empty', 'scalar', 'vector', 'bad_seal_count')}
    measured = item['native_header']
    if (item['schema'] != 'issued-header-transfer/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != app['images'] or (item['images'][name], item['images']['client']) != (service, client)
            or native['client_elf_sha256'] != client or native['reference_service_elf_sha256'][name] != service
            or item['production_tree_sha256'] != app['production_tree_sha256']
            or item['production_tree_sha256'] != source['production_boundary_tree_sha256']
            or item['tools_sha256'] != app['tools_sha256'] or item['tools_sha256'] != source['tools_sha256']
            or item['rustc_sha256'] != app['rustc_sha256'] or item['rustc_sha256'] != source['rustc_sha256']
            or measured['cut_set_sha256'] != commitment(cuts) or measured['entry_sha256'] != commitment(entries)
            or any(item['staged_sha256'][f] != app['staged_sha256'][f] for f in
                   ('private_peer.rs', 'issued_joint.rs', 'issued_worlds.rs'))
            or commitment({k: item[k] for k in ('strict_no_cheating', 'semantic_controls', 'scope', 'ordinary', 'native_header')}) != 'fa9c420369ffff05072a63f74eb970b7108d7a62e5cff7a6df0015a0938d90c7'):
        raise ValueError('issued header transfer changes its issued ticket, native call, original stream or scope')
    return {'proof_sha256': RECEIPTS[ISSUED_HEADER_TRANSFER], 'service_sha256': service, 'client_sha256': client,
            'parents_sha256': item['parents_sha256'], 'native_header': measured, 'scope': item['scope']}


def selected_cancelled_client_response_wipe(name, service, client, evidence):
    item = evidence[CANCELLED_CLIENT_RESPONSE_WIPE]
    native = evidence[NATIVE_CLIENT_BUFFER_WIPE]
    owners = evidence[CLIENT_BUFFER_LIFETIME]
    parents = (NATIVE_CLIENT_BUFFER_WIPE, CLIENT_BUFFER_LIFETIME)
    scope,linked = item['scope'],item['linked']
    statements = {'CANCEL_BODY','CANCEL_CONSTRUCTOR','CANCEL_GUARD','CANCEL_MAIN_BODY_CALL',
                  'CANCEL_MAIN_RELEASE_CALL','CANCEL_MAIN_BOX_CALL','CANCEL_MAIN_OWNER_CALL','CANCEL_AUTHENTICATED_OWNER_DISPOSAL'}
    if (item['schema'] != 'cancelled-client-response-wipe/v1' or item['parents_sha256'] != {p:RECEIPTS[p] for p in parents}
            or item['images'] != native['images'] or item['images'] != owners['images']
            or item['images'][name] != service or item['images']['client'] != client
            or item['hol_core_sha256'] != native['hol_core_sha256'] or item['stock_arm_model_sha256'] != native['stock_arm_model_sha256']
            or item['strict_tools_sha256'] != owners['tools_sha256'] or item['strict_record_lemmas'] != 1
            or item['original_wipe_theorem_sha256'] != native['statement_sha256']['CLIENT_RESPONSE_COMPLETE']
            or set(item['statement_sha256']) != statements
            or item['semantic_controls'] != ['complete_mistaken_for_cancelled','wrong_drop_descriptor','eligible_output_path']
            or linked['response_destructor_sha256'] != native['linked']['destructors']['response']['sha256']
            or linked['helpers'] != {'error_constructor':0x5271e8,'box_allocation':0x38ac2c,
                                      'response_destructor':0x389578,'deallocator':0x38b0c8}
            or linked['direct_edges'] != {'0x38aad8':0x513518,'0x38aaf0':0x3890a8,'0x38ab00':0x38ac2c,
                                          '0x38ab10':0x389578,'0x3890c0':0x5271e8}
            or {k:(v['address'],v['bytes']) for k,v in linked['spans'].items()} !=
               {'main':(0x38aad0,68),'body':(0x513518,56),'guard':(0x3890a8,28),'construct':(0x513478,160)}
            or (scope['authenticated_status'],scope['exact_initialized_record_length'],scope['body_length']) != (2,10,0)
            or scope['guard_reaches_stdout'] is not False or scope['ordinary_cancellation_status'] is not True
            or scope['normal_return_of_error_helpers_required'] is not True or scope['caller_descriptor'] != 'X29 - 48'
            or scope['exit'] != 'entry to __rust_dealloc with all capacity bytes zero'
            or any(scope[k] is not None for k in ('whole_authenticated_session_native_execution','deallocator_return',
                                                  'forced_termination_cleanup','physical_disposal'))):
        raise ValueError('cancelled client response wipe selects another result, owner, or normal return boundary')
    return {'proof_sha256':RECEIPTS[CANCELLED_CLIENT_RESPONSE_WIPE],'closed_hol_theorems':len(statements),
            'source_record_theorems':item['strict_record_lemmas'],'scope':scope}


def selected_public_allocation_header(name, service, client, evidence):
    item = evidence[PUBLIC_ALLOCATION_HEADER]
    header = evidence[ISSUED_HEADER_TRANSFER]
    bank = evidence[RETURNED_HEADER_BANK]
    handoff = evidence[CLIENT_HANDOFF]
    encoder = evidence[NATIVE_ENCODER_ACCESS]
    parents = (ISSUED_HEADER_TRANSFER, RETURNED_HEADER_BANK, CLIENT_HANDOFF, NATIVE_ENCODER_ACCESS)
    cuts = {k: v for k, v in handoff['cuts'].items() if k.split('/')[0] in ('cli', 'request', 'request_header')}
    def digest(data):
        return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    claims = ('strict_no_cheating', 'semantic_controls', 'scope', 'ordinary', 'native', 'interfaces_sha256')
    if (item['schema'] != 'public-allocation-header/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != header['images'] or item['images'] != bank['images'] or item['images'] != encoder['images']
            or (item['images'][name], item['images']['client']) != (service, client)
            or handoff['client_elf_sha256'] != client or handoff['reference_service_elf_sha256'][name] != service
            or any(item[k] != header[k] or item[k] != bank[k] for k in ('production_tree_sha256', 'tools_sha256', 'rustc_sha256'))
            or any(item['staged_sha256'][p] != bank['staged_sha256'][p] for p in ('joint.rs', 'joint_routing.rs', 'finite_oracle.rs'))
            or any(item['staged_sha256'][p] != header['staged_sha256'][p] for p in ('stopped_cuts.rs', 'stopped_reading.rs', 'stopped_tester.rs'))
            or item['native']['solver_sha256'] != encoder['solver_tools_sha256']
            or len(cuts) != item['native']['parent_cuts'] or digest(cuts) != item['native']['parent_cut_sha256']
            or digest({k: item[k] for k in claims}) != 'ce5c138c1a3e42c56efe151b7dc7c97d79f9d4ba5c9e16a9ecf90a3da3c93fd7'):
        raise ValueError('public allocation header changes its deadline, eligible observer, native client or proof scope')
    return {'proof_sha256': RECEIPTS[PUBLIC_ALLOCATION_HEADER], 'service_sha256': service, 'client_sha256': client,
            'parents_sha256': item['parents_sha256'], 'interfaces_sha256': item['interfaces_sha256'], 'scope': item['scope']}


def selected_issued_execution_history(name, service, client, evidence):
    item=evidence[ISSUED_EXECUTION_HISTORY]
    returned=evidence[RETURNED_HEADER_BANK]
    workload=evidence[JOINT_WORKLOAD_REFINEMENT]
    header=evidence[ISSUED_HEADER_TRANSFER]
    model=evidence[ISSUED_MODEL_HANDLER]
    slots=evidence[INTERLEAVED_ISSUED_APPLICATION]
    parents=(RETURNED_HEADER_BANK,ISSUED_HEADER_TRANSFER,INTERLEAVED_ISSUED_APPLICATION,ISSUED_MODEL_HANDLER,JOINT_WORKLOAD_REFINEMENT)
    expected={k:RECEIPTS[k] for k in parents}
    inputs=item["inputs_sha256"]
    stage=item["staged_sha256"]
    ordinary=item["ordinary"]
    scope=item["scope"]
    amount=ordinary["finite_link_example"]
    def same(a,b):
        return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)
    def word_digest(x):
        return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    if (item["schema"]!="issued-execution-history/v1" or item["parents_sha256"]!=expected
            or any(inputs.get(k)!=v for k,v in expected.items())
            or any(item["images"]!=e["images"] for e in (returned,header,slots,model))
            or (item["images"][name],item["images"]["client"])!=(service,client)
            or any(item["tools_sha256"]!=e["tools_sha256"] or item["rustc_sha256"]!=e["rustc_sha256"]
                   for e in (returned,workload,header,slots,model))
            or not same(item["strict_no_cheating"],{'participant': 115, 'workload': 125})
            or not same(item["strict_dependencies"],{"header":header["strict_no_cheating"],"model":model["strict_no_cheating"]})
            or stage["participant"]["portable.rs"]!=stage["workload"]["portable.rs"]
            or inputs["proof/issued-execution-history/portable.rs"]!=stage["participant"]["portable.rs"]
            or any(stage["participant"][k]!=returned["staged_sha256"][k] for k in ("dispatch.rs","joint.rs","returned_journal.rs"))
            or any(stage["workload"][k]!=workload["staged_sha256"][k] for k in ("app.rs","bridge.rs","marginal.rs","dispatch.rs","joint.rs"))
            or any(inputs["proof/joint-workload-refinement/"+k]!=workload["inputs_sha256"]["proof/joint-workload-refinement/"+k]
                   for k in ("stage.py","bridge.rs","refine.py"))
            or not same(amount,{'common_weight': 6, 'participant_vote_interval': [2, 3], 'physical_tickets': [2, 3, 1], 'reference_tickets': [1, 2], 'refinements': [2, 1], 'scaled_reference_votes': 2, 'unmatched_after_one_public_byte_change': 3, 'unmatched_weight': 1}) or not same(scope,{'deadline_availability': 'required independently', 'deployment_population': None, 'edge': 'issued workload endpoint to returned-header execution', 'known': 'matching prefix and entire chronological joint word at an installed cut', 'observer': 'same public prefix, private-aware environment, public-only host and common test', 'outer_weights': 'both marginal refinements and a joint packet association required', 'physical_return_word': 'retained separately; projected choices must follow the coarse observer', 'production_probability': None, 'timestamps': None, 'unknown': 'uninstalled header return or incomplete operation', 'unknown_vote_interval': [0, 1]})
            or not same(ordinary["observer_values"],{'both_completed': True, 'failed_flush_after_full_receipt': None, 'other_incarnation': False, 'positive_then_failed': None, 'positive_then_zero': None, 'raw_before_install': None, 'sibling_return_before_its_install': None, 'stop_after_B': False}) or word_digest(ordinary["captured_words"])!='d2c599a363ba1620258c72d0e5dd000decd0edfb5ade844c688bd5ecaec4d64a'
            or set(item["semantic_controls"])!=set(['erase_pending_sibling_return', 'erase_private_reply_variant', 'forgive_unmatched_observation', 'ignore_host_choice', 'ignore_recipient_incarnation', 'invent_full_header_checkpoint', 'lose_private_record_result', 'use_full_wire_after_short_return'])):
        raise ValueError("different issued execution history")
    digest = RECEIPTS[ISSUED_EXECUTION_HISTORY]
    return {"receipt_sha256": digest, "proof_sha256": digest, "joint_word_codec_sha256":stage["participant"]["portable.rs"],
            "checked":item["strict_no_cheating"],"unknown_vote_interval":scope["unknown_vote_interval"],
            "mixed_fixture":amount,"deployment_population":scope["deployment_population"]}


def selected_repeated_header_deadline(name, service, client, evidence):
    item = evidence[REPEATED_HEADER_DEADLINE]
    header = evidence[PUBLIC_ALLOCATION_HEADER]
    history = evidence[ISSUED_EXECUTION_HISTORY]
    parents = (PUBLIC_ALLOCATION_HEADER, ISSUED_EXECUTION_HISTORY, REQUEST_HEADER_SOURCE_VIEW, STOPPED_PRIVATE_RECEIPT_HEADER)
    checked = ('staged_sha256', 'strict_no_cheating', 'semantic_controls', 'ordinary', 'scope')
    commitment = hashlib.sha256(json.dumps({k: item[k] for k in checked}, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    original_modules = ('joint.rs', 'joint_routing.rs', 'finite_oracle.rs', 'offer.rs', 'stopped_reading.rs', 'stopped_tester.rs', 'stopped_cuts.rs')
    if (item['schema'] != 'repeated-header-deadline/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['images'] != header['images'] or item['images'] != history['images']
            or (item['images'][name], item['images']['client']) != (service, client)
            or item['interfaces_sha256'] != header['interfaces_sha256']
            or any(item[k] != header[k] or item[k] != history[k] for k in ('tools_sha256', 'rustc_sha256'))
            or item['inputs_sha256']['proof/issued-execution-history/portable.rs'] != history['staged_sha256']['participant']['portable.rs']
            or any(item['staged_sha256'][f] != header['staged_sha256'][f] for f in original_modules)
            or commitment != '046217ec80856bf0b28c443c2695ed6264fc226f9b27141135b69af6a4cea486'):
        raise ValueError('repeated header deadline changes its experiment, addressed observer, clock or scope')
    return {'proof_sha256': RECEIPTS[REPEATED_HEADER_DEADLINE], 'service_sha256': service, 'client_sha256': client,
            'parents_sha256': item['parents_sha256'], 'strict_no_cheating': item['strict_no_cheating'], 'scope': item['scope']}


def selected_returned_prefix_observer(name, service, client, evidence):
    item=evidence[RETURNED_PREFIX_OBSERVER]
    history=evidence[ISSUED_EXECUTION_HISTORY]
    header=evidence[ISSUED_HEADER_TRANSFER]
    detector=evidence[STOPPED_PRIVATE_RECEIPT_HEADER]
    parents=(ISSUED_EXECUTION_HISTORY,ISSUED_HEADER_TRANSFER,STOPPED_PRIVATE_RECEIPT_HEADER)
    expected={k:RECEIPTS[k] for k in parents}
    staged=item["staged_sha256"]
    inputs=item["inputs_sha256"]
    def exact(a,b):
        return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)
    if (item["schema"]!="returned-prefix-observer/v1" or item["parents_sha256"]!=expected
            or any(inputs.get(k)!=v for k,v in expected.items())
            or any(item["images"]!=e["images"] for e in (history,header,detector))
            or (item["images"][name],item["images"]["client"])!=(service,client)
            or any(item["tools_sha256"]!=e["tools_sha256"] or item["rustc_sha256"]!=e["rustc_sha256"] for e in (history,header,detector))
            or not exact(item["strict_no_cheating"],{'boundary': 892, 'participant': 157}) or not exact(item["ordinary"],{'addresses': [[0, 7], [1, 5]], 'cross_incarnation_bytes': 0, 'earlier_match_survives_failed_finish': True, 'external_connections': 0, 'failed_finish_private_status': None, 'fixture_sha256': '2a8ca1064cbd81ac2227d56c138c6b62bce86ac4033e78259d64dff829d38eb7', 'latch_widths': [0, 1, 2, 3, 4], 'owners': [19, 23], 'pending_inside_actual_raw': 28, 'production_probability': None, 'proper_prefixes': [0, 1, 2, 3], 'repetitions': 2, 'sibling_reply_known_before_install': True, 'summary': '4 overlapping schedules; 8 terminal prefixes; 28 witnessed unreturned calls; 1 preserved earlier match and 1 unresolved failed finish', 'two_distinct_complete_headers_before_install': True})
            or not exact(item["scope"],{'deployment_probability': None, 'elapsed_time': None, 'header_prelude_bytes': 88, 'issue': 'existing Transfer callback with demand and owner; zero bytes inferred', 'known_private': 'addressed status on all earlier cuts and any earlier match despite a failed finish', 'known_public': 'addressed header bytes on an actual returned raw write', 'known_workload_test': 'fixed private-status test and same coarse environment and host choices', 'production_population': None, 'source_registration': 'same lane, incarnation and public monitor ownership required', 'unknown_private': 'incomplete resumed exchange without an earlier matching delivery', 'width_zero_requires_reached_cut': True, 'wire_at_issue': 'unchanged at the last observed return'}) or sorted(item["semantic_controls"])!=['accept_unreturned_kth_byte', 'charge_failed_finish_as_false', 'credit_stale_incarnation', 'fabricate_return_at_issue', 'ignore_private_delivery', 'invent_unreached_empty_reading', 'keep_call_pending_after_return', 'move_stopped_cut_into_future', 'return_another_position', 'shorten_the_actual_return']
            or set(staged["boundary"])!=set(header["staged_sha256"])
            or any(staged["boundary"].get(k)!=v for k,v in header["staged_sha256"].items() if k not in ("header.rs","header_lockstep.rs"))
            or any(staged["participant"].get(k)!=v for k,v in history["staged_sha256"]["participant"].items()
                   if k not in ("driver.rs","capture.rs","endpoint.rs","lib.rs"))
            or any(inputs[f"proof/stopped-private-receipt-header/{k}.rs"]!=detector["inputs_sha256"][f"proof/stopped-private-receipt-header/{k}.rs"]
                   for k in ("observer","tester"))
            or any(inputs[f"proof/returned-prefix-observer/{k}.rs"]!=staged["participant"][f"{k}.rs"]
                   for k in ("journal","events","observed","ownership","sensor"))):
        raise ValueError("different returned prefix observer")
    return {"proof_sha256":RECEIPTS[RETURNED_PREFIX_OBSERVER],"service_sha256":service,"client_sha256":client,
            "checked":item["strict_no_cheating"],
            "pending_inside_actual_raw":item["ordinary"]["pending_inside_actual_raw"],
            "latch_widths":item["ordinary"]["latch_widths"],"private_scope":item["scope"]["known_private"],
            "unknown_private":item["scope"]["unknown_private"],"deployment_probability":item["scope"]["deployment_probability"]}


def selected_client_session(name, service, client, evidence):
    attested, frames, clock, native = (evidence[p] for p in (ATTESTED_SESSION, SESSION_FRAMES, CLOCK_WINDOW, OBSERVED_CLIENT))
    historical = evidence[HISTORICAL_OFFER]['archived_aws']
    wire = evidence[OFFER_WIRE]['shared_result']['paired_socket_run']
    relay = evidence[NATIVE_RELAY]
    recorded = evidence[PAIRED_MODEL]['schedules']['max']['model-answer']['peers'][name]
    sources = attested['inputs_sha256']
    client_sources = evidence[CLIENT_APPROVAL]['source_sha256']
    root = 'tee/nitro/aws-root.der'
    if (sources[PACKAGED_OFFER] != RECEIPTS[PACKAGED_OFFER]
            or any(sources[p] != client_sources[p] for p in (root, 'tee/boundary/src/nitro_client.rs',
                                                              'tee/boundary/src/client.rs', 'tee/boundary/src/effects.rs'))
            or any(sources[p] != frames['inputs_sha256'][p] for p in ('tee/nitro/src/bin/client.rs',
                       'tee/nitro/src/protocol.rs', 'tee/src/channel.rs', 'tee/boundary/src/effects.rs'))
            or sources['tee/nitro/src/verify.rs'] != evidence[HISTORICAL_OFFER]['inputs_sha256']['tee/nitro/src/verify.rs']):
        raise ValueError('session approval and frame proofs select different client sources')
    suffix = frames['archive_shapes']['native_completed_suffixes'][name]
    images = relay['native_image_sha256']
    if (frames['parents_sha256'] != {p: RECEIPTS[p] for p in (PACKAGED_OFFER, NATIVE_RELAY)}
            or frames['inputs_sha256'][PAIRED_MODEL] != relay['input_sha256'][PAIRED_MODEL]
            or images['service_sha256'][name] != service or images['client_sha256'] != client
            or frames['phases'] != ['challenge','offer','first','second','request','response','receipt']
            or suffix['suffix_payload_lengths'] != [48,48,47,36,32]
            or suffix['frame_sha256'] != recorded['frame_sha256']):
        raise ValueError('session frame proof selects a different native exchange')
    interval = clock['immutable_aws_replay']
    lo, hi = interval['intersection_seconds']
    if (clock['parents_sha256'] != {HISTORICAL_OFFER: RECEIPTS[HISTORICAL_OFFER]}
            or interval['document_sha256'] != historical['document_sha256']
            or interval['root_sha256'] != historical['embedded_root_sha256']
            or interval['timestamp_ms'] != historical['document_timestamp_ms']
            or interval['original_single_instant_path_and_freshness_agreements'] != hi - lo + 1
            or not lo <= historical['verification_unix_seconds'] <= hi
            or interval['service_document_result'] != historical['service_rejection_stage']):
        raise ValueError('session time proof selects a different certificate path, clock or archived verdict')
    observer_files = ('tee/release/observe_client_session.py', 'tee/release/qualify_client_session.py',
                      'tee/release/qualify_offer.py', 'tee/release/gate.py', 'proof/client-session-frames/session_frames.py')
    observer_pins = {p: native['inputs_sha256'][p] for p in observer_files}
    copy_pin = hashlib.sha256(inspect.getsource(copy_trusted_client).encode()).hexdigest()
    if (any(gate.digest(gate.ROOT / p) != expected for p, expected in observer_pins.items())
            or native['source_functions_sha256']['tee/release/validate_application_release.py::copy_trusted_client'] != copy_pin):
        raise ValueError('session observer source differs from its checked native run')
    rejection = native['archival_public_input']
    runs = native['runs']
    if (native['parents_sha256'] != {p: RECEIPTS[p] for p in (OFFER_WIRE, PARTIAL_OFFER)}
            or native['client_sha256'] != client or rejection['frame_sha256'] != wire['frame_sha256']
            or rejection['document_sha256'] != interval['document_sha256']
            or native['inputs_sha256']['proof/client-session-frames/session_frames.py'] !=
               frames['inputs_sha256']['proof/client-session-frames/session_frames.py']
            or native['two_distinct_guest_generated_challenges'] is not True or len(runs) != 2
            or any(run['child_socket_inode_verified'] is not True or run['client_exit_status'] != 1
                   or run['first_noise_bytes_before_eof'] != 0 or run['archive_exists'] is not False
                   or run['offer_verifier_calls'] != 0 or run['archive_publish_calls'] != 0
                   or run['guest_to_observer_bytes'] != 36 or run['observer_to_guest_bytes'] != wire['framed_bytes']
                   for run in runs)):
        raise ValueError('session observer selects a different native client, frame or rejection')
    return {'service_elf_sha256': service, 'client_elf_sha256': client,
            'client_source_revision': evidence[CLIENT_APPROVAL]['checked_result']['client_source'],
            'proof_sha256': {p: RECEIPTS[p] for p in (ATTESTED_SESSION, SESSION_FRAMES, CLOCK_WINDOW, OBSERVED_CLIENT)},
            'ordinary_source_sha256': {p: digest for p, digest in sources.items() if p.startswith('tee/')},
            'native_attestation_time': selected_native_attestation_time(client, evidence),
            'native_approval_clock': selected_native_approval_clock(client, evidence),
            'native_reference_approval': selected_native_reference_approval(name, service, client, evidence),
            'native_service_record_sites': selected_native_service_record_sites(name, service, evidence),
            'native_client_provider_prefixes': selected_native_client_provider_prefixes(client, evidence),
            'client_access_monitor': selected_client_access_monitor(client, evidence),
            'two_client_access_observation': selected_two_client_access_observation(client, evidence),
            'native_overlap_projection': selected_native_overlap_projection(client, evidence),
            'paused_native_client': selected_paused_native_client(client, evidence),
            'application_authentication_coverage': selected_authentication_coverage(evidence),
            'optimal_authentication_coverage': selected_optimal_authentication_coverage(evidence),
            'online_authentication_coverage': selected_online_authentication_coverage(evidence),
            'multiround_authentication_coverage': selected_multiround_authentication_coverage(evidence),
            'service_request_open_prefix': selected_service_request_open(evidence),
            'native_client_record_sites': selected_native_client_record_sites(client, evidence),
            'native_packet_events': selected_native_packet_events(name, service, client, evidence),
            'active_record_exchange': selected_active_records(evidence),
            'causal_record_authentication': selected_causal_record_auth(evidence),
            'packet_authentication_cost': selected_packet_auth_cost(evidence),
            'packet_scheduler_resources': selected_packet_scheduler_resources(evidence),
            'pending_packet_activations': selected_pending_packet_activations(evidence),
            'blocked_client_continuations': selected_blocked_client_continuations(evidence),
            'blocked_client_packet_replay': selected_blocked_client_packet_replay(evidence),
            'client_body_stop_observer': selected_client_body_stop_observer(evidence),
            'overlapping_packet_arbiter': selected_overlapping_packet_arbiter(evidence),
            'partial_session_cancellation': selected_partial_session_cancellation(evidence),
            'native_partial_handshake_stop': selected_native_partial_handshake_stop(client,evidence),
            'streaming_fifo_scheduler': selected_streaming_fifo_scheduler(evidence),
            'ready_delivery_scheduler': selected_ready_delivery_scheduler(evidence),
            'stopped_issuer_handoff': selected_stopped_issuer_handoff(evidence),
            'issuer_packet_application': selected_issuer_packet_application(evidence),
            'packet_resource_frontier': selected_packet_resource_frontier(evidence),
            'packet_blind_integrity': selected_packet_blind_integrity(evidence),
            'packet_blind_work': selected_packet_blind_work(evidence),
            'packet_exposed_integrity': selected_packet_exposed_integrity(evidence),
            'packet_uniform_size_guard': selected_packet_uniform_size_guard(evidence),
            'packet_exposed_tester_work': selected_packet_exposed_tester_work(evidence),
            'packet_primitive_certificates': selected_packet_primitive_certificates(evidence),
            'empty_handshake_privacy': selected_empty_handshake_privacy(evidence),
            'traffic_privacy': selected_traffic_privacy(evidence),
            'hkdf_prf': selected_hkdf_prf(evidence),
            'hash_collision': selected_hash_collision(evidence),
            'odh_extract': selected_packet_odh_extract(evidence),
            'entropy_key_hazards': selected_entropy_key_hazards(name, service, client, evidence),
            'stopped_entropy_application': selected_stopped_entropy_application(name, service, client, evidence),
            'joint_workload_refinement': selected_joint_workload_refinement(name, service, client, evidence),
            'release_workload_estimate': selected_release_workload_estimate(name, service, client, evidence),
            'shared_online_application_driver': selected_shared_online_application_driver(evidence),
            'fresh_issuer_coverage': selected_fresh_issuer_coverage(evidence),
            'fresh_issuer_responder': selected_fresh_issuer_responder(evidence),
            'retained_ticket_population': selected_retained_ticket_population(evidence),
            'distinct_approval_quota': selected_distinct_approval_quota(evidence),
            'approval_statement_reuse': selected_approval_statement_reuse(evidence),
            'approval_game_marginals': selected_approval_game_marginals(evidence),
            'single_challenge_fork': selected_single_challenge_fork(evidence),
            'application_prefix_coupling': selected_application_prefix_coupling(evidence),
            'ready_policy_cost': selected_ready_policy_cost(evidence),
            'queued_native_access': selected_queued_native_access(evidence),
            'queued_authentication_verdict': selected_queued_authentication_verdict(evidence),
            'final_byte_choice_coupling': selected_final_byte_choice_coupling(evidence),
            'final_byte_prefix_credit': selected_final_byte_prefix_credit(evidence),
            'branching_prefix_reservation': selected_branching_prefix_reservation(evidence),
            'paired_socket_prefix_projection': selected_paired_socket_prefix_projection(evidence),
            'public_response_receipt': selected_public_response_receipt(name, service, client, evidence),
            'metered_receipt_bank': selected_metered_receipt_bank(name, service, client, evidence),
            'received_byte_receipt_budget': selected_received_byte_receipt_budget(name, service, client, evidence),
            'paired_receipt_policy_law': selected_paired_receipt_policy_law(evidence),
            'online_application_prefix_driver': selected_online_application_prefix_driver(evidence),
            'native_conditioned_prefix': selected_native_conditioned_prefix(name, service, client, evidence),
            'observed_full_byte_driver': selected_observed_full_byte_driver(name, service, client, evidence),
            'stopped_native_fragments': selected_stopped_native_fragments(name, service, client, evidence),
            'guest_vsock_dequeue': selected_guest_vsock_dequeue(name, service, evidence),
            'committed_tcp_reader': selected_committed_tcp_reader(name, service, client, evidence),
            'native_request_queue': selected_native_request_queue(name, service, client, evidence),
            'native_encoder_access': selected_native_encoder_access(name, service, client, evidence),
            'encoder_header_resolution': selected_encoder_header_resolution(name, service, client, evidence),
            'directed_session_wire': selected_directed_session_wire(name, service, client, evidence),
            'native_last_response_byte': selected_native_last_response_byte(evidence),
            'snow_last_response_byte': selected_snow_last_response_byte(evidence),
            'packet_authentication_origin': selected_packet_auth_origin(evidence),
            'source_record_integrity': selected_source_record_integrity(evidence),
            'application_authentication_bound': selected_application_auth_bound(evidence),
            'relayed_handler_output': selected_relayed_handler(evidence),
            'interrupted_client_exchange': selected_interrupted_exchange(evidence),
            'returning_service': selected_returning_service(evidence),
            'receipt_interruption_replay': selected_receipt_interruption(evidence),
            'multiplexed_relay': selected_multiplexed_relay(evidence),
            'stopped_committed_reader': selected_stopped_committed_reader(name, service, client, evidence),
            'stopped_reader_schedule_loss': selected_stopped_reader_schedule_loss(name, service, client, evidence),
            'bounded_committed_reader': selected_bounded_committed_reader(name, service, client, evidence),
            'total_public_rank': selected_total_public_rank(name, service, client, evidence),
            'stopped_ring_schedule': selected_stopped_ring_schedule(name, service, client, evidence),
            'generated_responder_commit': selected_generated_responder_commit(name, service, client, evidence),
            'total_responder_enrollment': selected_total_responder_enrollment(name, service, client, evidence),
            'feedback_responder_reader': selected_feedback_responder_reader(name, service, client, evidence),
            'ideal_responder_origin': selected_ideal_responder_origin(name, service, client, evidence),
            'fixed_route_approval_frontier': selected_fixed_route_approval_frontier(name, service, client, evidence),
            'joint_approval_game': selected_joint_approval_game(name, service, client, evidence),
            'fixed_route_issued_service': selected_fixed_route_issued_service(name, service, client, evidence),
            'transparent_issued_service': selected_transparent_issued_service(name, service, client, evidence),
            'issued_model_handler': selected_issued_model_handler(name, service, client, evidence),
            'interleaved_issued_application': selected_interleaved_issued_application(name, service, client, evidence),
            'forwarded_offer_receipt': selected_forwarded_offer_receipt(name, service, client, evidence),
            'client_buffer_lifetime': selected_client_buffer_lifetime(name, service, client, evidence),
            'native_client_buffer_wipe': selected_native_client_buffer_wipe(name, service, client, evidence),
            'cancelled_client_response_wipe': selected_cancelled_client_response_wipe(name, service, client, evidence),
            'issued_responder_application': selected_issued_responder_application(name, service, client, evidence),
            'issued_responder_flight': selected_issued_responder_flight(name, service, client, evidence),
            'causal_ideal_submission': selected_causal_ideal_submission(evidence),
            'request_header_source_view': selected_request_header_source_view(evidence),
            'stopped_private_receipt_header': selected_stopped_private_receipt_header(name, service, client, evidence),
            'causal_issued_application': selected_causal_issued_application(name, service, client, evidence),
            'returned_header_bank': selected_returned_header_bank(name, service, client, evidence),
            'issued_header_transfer': selected_issued_header_transfer(name, service, client, evidence),
            'issued_execution_history': selected_issued_execution_history(name, service, client, evidence),
            'returned_prefix_observer': selected_returned_prefix_observer(name, service, client, evidence),
            'public_allocation_header': selected_public_allocation_header(name, service, client, evidence),
            'repeated_header_deadline': selected_repeated_header_deadline(name, service, client, evidence),
            'causal_tcp_flight': selected_causal_tcp_flight(name, service, client, evidence),
            'owned_noise_exchange': selected_owned_noise(evidence),
            'duplex_traffic_keys': selected_duplex_traffic(name, service, client, evidence),
            'owned_duplex_session': selected_owned_duplex(evidence),
            'monitored_session': selected_monitored_session(client, attested, evidence),
            'duplex_response': selected_duplex_response(name, service, client, attested, relay, evidence),
            'monitored_session_owner': selected_session_owner(evidence),
            'phases': frames['phases'], 'authenticated_reference_suffix_payload_bytes': suffix['suffix_payload_lengths'],
            'client_build': selected_session_build(client, evidence[SESSION_BUILD], attested, evidence[CLIENT_APPROVAL]),
            'observer_source_sha256': observer_pins, 'observer_client_copy_sha256': copy_pin,
            'historical_client_rejections_before_first_flight': len(runs),
            'historical_certificate_path_and_freshness_seconds': [lo, hi], 'historical_service_claims_accepted': False,
            'scope': 'Source approval, client receipt flush and complete output authorization with pinned native controls. '
                     'Release selection alone supplies no live observation.'}


def selected_client_tag(client, evidence):
    record, predecessor = evidence[CLIENT_OPEN], evidence[CLIENT_SECOND]
    symbols, const = record['verified_symbols'], record['verified_constants']
    common = ('client_open', 'client_decrypt', 'client_second_read', 'client_connect', 'client_snow_cipher_set')
    expected_vectors = {'valid': 4, 'changed_tag': 512, 'changed_ad': 128, 'changed_key': 128, 'changed_nonce': 256}
    if (record['selected_elf_sha256'] != client or predecessor['client_elf'] != client
            or record['source_sha256'][CLIENT_SECOND] != RECEIPTS[CLIENT_SECOND]
            or record['source_sha256'][CLIENT_OPEN_LOG] != gate.digest(gate.ROOT / CLIENT_OPEN_LOG)
            or any(symbols[k]['sha256'] != predecessor['code'][k] for k in common)
            or any(const[k] != v for k, v in predecessor['constants'].items())
            or symbols['client_open']['pc'] != '0x5137d0' or symbols['client_second_read']['pc'] != '0x384398'
            or const['cipher_decrypt']['address'] != '0x5f0d80' or const['cipher_decrypt']['target'] != symbols['client_decrypt']['pc']
            or const['cipher_decrypt']['target'] != '0x514534' or const['cipher_set']['target'] != '0x514518'
            or const['cipher_zero_key']['bytes'] != 32 or const['cipher_zero_key']['sha256'] != hashlib.sha256(bytes(32)).hexdigest()
            or record['vectors_by_qemu_profile'] != {cpu: expected_vectors for cpu in ('max', 'cortex-a53')}):
        raise ValueError('client tag proof selects a different reader, key slot, native target or vector verdict')
    hashes = checked_machine_exports(CLIENT_OPEN_LOG, CLIENT_OPEN_EXPORTS, record['kernel_transcript_sha256'],
                                     record['theorem_statement_sha256'])
    return {'client_elf_sha256': client, 'reader_call': '0x3845e0', 'open_entry': symbols['client_open']['pc'],
            'accept': '0x3845f0', 'reject': '0x384780', 'key_bytes': 32, 'nonce': 0, 'associated_data_bytes': 32,
            'ciphertext_bytes': 0, 'tag_bytes': 16, 'cleared_key_bytes': 32,
            'kernel_log_sha256': record['kernel_transcript_sha256'], 'statements_sha256': hashes,
            'report_sha256': RECEIPTS[CLIENT_OPEN], 'vectors_by_qemu_profile': record['vectors_by_qemu_profile'],
            'scope': 'The native reader accepts exactly the RFC 8439 tag for these physical call arguments, '
                     'then returns zero plaintext bytes. Both verdicts retire the installed key. '
                     'Attested peer identity, key origin and the code and memory layout conditions are separate.'}


def selected_handshake_keys(name, service, client, evidence, transport_open):
    second = evidence[CLIENT_SECOND]
    flow, hol = second['original_success_flow'], second['native_hol']
    # The client executable is shared. The paired socket observations in this
    # receipt exercised only the original responder, even when selecting framed.
    reference_service = evidence[AGREEMENT]['elf_sha256']
    if (second['client_elf'] != client or second['original_service_elf'] != reference_service
            or second['sources'][STANDARD_WRITER] != RECEIPTS[STANDARD_WRITER]
            or second['sources'][RESPONDER_OWNER] != RECEIPTS[RESPONDER_OWNER]
            or flow['endpoint'] != 'caller LR'
            or flow['calls'] != ['first writer', 'second-flight HKDF', 'empty Split', 'installed ordered keys']
            or flow['memcpy_lengths'][-1] != 291):
        raise ValueError('client second-flight image, predecessor or returned key installation disagrees')
    statements = checked_machine_exports(CLIENT_LOG, CLIENT_EXPORTS, hol['log_sha256'], hol['statement_sha256'])
    client_result = {
        'client_elf_sha256': client, 'entry': '0x3833a0', 'return': 'caller LR', 'send_key': 'T1', 'receive_key': 'T2',
        'report_sha256': RECEIPTS[CLIENT_SECOND], 'kernel_log_sha256': hol['log_sha256'], 'statements_sha256': statements,
        'paired_socket_reference_service_sha256': reference_service,
        'scope': 'Accepted Ready object through the returned ordered client keys under the stated provider and stream '
                 'contracts. The client_second_flight_tag result checks the keyed reader’s authentication verdict at its native call.'}
    owner_path = FRAMED_OWNER if name == 'framed' else RESPONDER_OWNER
    owner = evidence[owner_path]
    owner_client = owner['client_elf'] if name == 'framed' else owner['cross_image']['client_elf']
    replay = evidence[INTEGRATION]['accepted_replay']
    refs = (CONSTRUCTOR, AGREEMENT, STANDARD_WRITER, FINISHED, INTEGRATION, ACCEPTED_REQUEST)
    if (owner['service_elf'] != service or owner_client != client
            or replay['service_elf_sha256'] != reference_service
            or evidence[CONSTRUCTOR]['elf_sha256'] != reference_service
            or (name == 'original' and service != reference_service)
            or any(owner['sources'][p] != RECEIPTS[p] for p in refs)
            or sum(r['elf_sha256'] == service for r in evidence[ACCEPTED_REQUEST]['images']) != 1):
        raise ValueError('first-request owner selects a different service, client or handshake predecessor')
    expected = {}
    for receipt, exports in (
            (CONSTRUCTOR, ('CANDIDATE_RESPONDER_VERIFIED_INITIAL_STATE',)),
            (AGREEMENT, ('CANDIDATE_NOISE_WRITER_VERIFIED_RETURN', 'CANDIDATE_NOISE_READER_VERIFIED_RETURN',
                         'CANDIDATE_NOISE_HONEST_HANDSHAKE', 'DALEK_HONEST_SHARED')),
            (STANDARD_WRITER, ('CLIENT_WRITER_STANDARD_RETURN',))):
        expected.update({k: evidence[receipt]['statement_sha256'][k] for k in exports})
    expected['CANDIDATE_NOISE_SPLIT_NATIVE'] = replay['all_statements_sha256']['CANDIDATE_NOISE_SPLIT_NATIVE']
    public = transport_open['public_entry_to_public_return']
    wire_range = owner['ranges']['request_wire_inclusive']
    if (owner['upstream_statements'] != expected
            or owner['trace']['seen'] != ['constructor', 'worker finish', 'worker receives under first split output']
            or owner['trace']['callees'][-2:] != ['0xb41e90/0xb0801c', public['pc'] + '/0xb08048']
            or wire_range != [25, public['service_maximum_payload_bytes'] + 16]):
        raise ValueError('first-request owner does not match the checked Split, decrypt entry or wire extent')
    qualification = {}
    if name == 'framed':
        binding = owner['native_bindings']
        original_inputs = evidence[CONSTRUCTOR]['bound_images']
        bound_digest = hashlib.sha256(json.dumps(original_inputs, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        offer = evidence[OFFER_WIRE]
        offer_row = offer['profiles'][name]
        report = {'profile': name, 'service_sha256': service, **offer['shared_result']}
        offer_digest = hashlib.sha256((json.dumps(report, sort_keys=True, indent=2) + '\n').encode()).hexdigest()
        if (owner['profile'] != name or owner['reference_service_elf'] != reference_service
                or owner['reference_joint_log_sha256'] != evidence[CONSTRUCTOR]['joint_kernel_log_sha256']
                or owner['reference_joint_log_sha256'] != evidence[AGREEMENT]['joint_kernel_log_sha256']
                or original_inputs != evidence[AGREEMENT]['bound_images']
                or len(original_inputs) != 119 or binding['native_snapshot_count'] != len(original_inputs)
                or bound_digest != binding['native_snapshots_sha256']
                or binding['endpoint_constants_sha256'] != evidence[FINISHED]['handshake_constants_sha256']
                or owner['sources'][OFFER_WIRE] != RECEIPTS[OFFER_WIRE] or owner['sources'][COMPLETE_OPEN] != RECEIPTS[COMPLETE_OPEN]
                or owner['open_statement_sha256'] != public['statements_sha256']['CANDIDATE_SNOW_OPEN_PUBLIC']
                or owner['open_report_sha256'] != public['proof_report_sha256']
                or offer_row['service_sha256'] != service or offer['shared_result']['client_sha256'] != client
                or offer_row['complete_cli_sha256'] != offer_digest or owner['offer_wire_report_sha256'] != offer_digest):
            raise ValueError('framed owner snapshots, linked public open or selected offer report disagree')
        qualification = {'reference_service_sha256': reference_service, 'native_snapshots_sha256': bound_digest,
                         'rebound_native_snapshots': len(original_inputs), 'offer_wire_report_sha256': offer_digest,
                         'original_reference_receipts_sha256': {p: RECEIPTS[p] for p in (CONSTRUCTOR, AGREEMENT, INTEGRATION)},
                         'issued_offer_document_bytes': owner['ranges']['issued_offer_document_inclusive']}
    return client_result, {**qualification,
        'service_elf_sha256': service, 'report_sha256': RECEIPTS[owner_path],
        'open_statement_sha256': public['statements_sha256']['CANDIDATE_SNOW_OPEN_PUBLIC'],
        'handshake_statements_sha256': expected, 'decrypt_pc': public['pc'], 'wire_bytes': wire_range,
        'receive_key': 'T1', 'nonce': 0, 'associated_data_bytes': 0,
        'scope': 'The selected successful worker supplies its own responder Split T1 to its first request open '
                 'under the checked helper, memory and I/O contracts. Matching the client requires an honest '
                 'peer and the same handshake flights.'}


def selected_first_flight_verdict(name, service, evidence):
    record = evidence[FIRST_FLIGHT_VERDICT]
    receiver = evidence[FIRST_FLIGHT_RESPONDER]['images'][name]
    row = record['images'][name]
    handoff = hashlib.sha256(json.dumps(receiver, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    if (row['elf_sha256'] != service or receiver['elf_sha256'] != service
            or row['input_report_sha256'] != handoff or record['handoff_sha256'] != RECEIPTS[FIRST_FLIGHT_RESPONDER]):
        raise ValueError('first-flight verdict selects a different service or received frame')

    # The original cold kernel contains 384 exports. Rebind only the five used here
    # to the report for the selected image and its extracted code and constant map.
    raw_log, raw_cold = (gzip.decompress((gate.ROOT / p).read_bytes()) for p in (FIRST_FLIGHT_KERNEL, FIRST_FLIGHT_COLD))
    log_hash, cold_hash = (hashlib.sha256(raw).hexdigest() for raw in (raw_log, raw_cold))
    if (log_hash != 'a0878d6bd8c5123cad74fb1556d6efb906eca4fcdd5d0632a928cb4f9ee0a9f8'
            or cold_hash != '3e94c9c3a4721df929e7297df09b8fa9ce479a5a2ac5222bd05d230a8aaa5e5c'
            or row['kernel_log_sha256'] != log_hash or row['cold_receipt_sha256'] != cold_hash):
        raise ValueError('first-flight verdict uses a different native transcript or cold receipt')
    cold = json.loads(raw_cold)
    log = raw_log.decode()
    statements = {}
    for label in FIRST_FLIGHT_EXPORTS:
        term = cold['theorems'][label]
        if (log.count(f'ZDR_THEOREM {label}\n{term}\nZDR_END_THEOREM {label}\n') != 1
                or not term.startswith('|- ') or label in cold['conditional_machine_theorems']
                or term.count('ensures arm') != (0 if label == 'SNOW_HANDSHAKE_TAG_RFC8439' else 1)):
            raise ValueError('missing closed first-flight kernel export ' + label)
        statements[label] = hashlib.sha256(term.encode()).hexdigest()
    inputs = row['bound']
    if (not log.endswith('ZDR_NATIVE_WIPE_PROOF_COMPLETE\n') or cold['passed'] is not True
            or cold['elf_sha256'] != row['source_kernel_elf_sha256'] or cold['logs']['kernel.log'] != log_hash
            or cold['elf_sha256'] != evidence[FIRST_FLIGHT_RESPONDER]['images']['original']['elf_sha256']
            or statements != row['statements_sha256'] or inputs['snapshots'] != 45
            or inputs['snapshots_sha256'] != 'ead0d6b792fd3aba556df0991bd9b35d384412d183acec1f8eae9173e183466f'
            or inputs['constants'] != {n: item['sha256'] for n, item in cold['linked_constants'].items()}):
        raise ValueError('first-flight verdict reference service, statements or selected native inputs disagree')

    layout = row['physical_layout']
    if (layout != {'snow_base': -4544, 'snow_frame_bytes': 1056, 'reader_frame_bytes': 656,
                   'key_retired_bytes': 32, 'saved_x19_through_x29': True, 'reader_return': '0xb08ab8',
                   'worker_failure': '0xb13848', 'response_frame': '0xb06554'}
            or row['qemu'] != {'accepted': 12, 'changed_tag': 12, 'other_recipient': 12}):
        raise ValueError('first-flight verdict stack layout or independent native observations disagree')
    states = {'match': 'first expand and SHA256(mixed transcript || received tag)', 'mismatch': 'unchanged'}
    for verdict, state in states.items():
        cut = row['reader'][verdict]
        accepted = verdict == 'match'
        if (cut['state'] != state or cut['option'] != int(accepted) or cut['retired_bytes'] != 32
                or cut['peer_bytes'] != (32 if accepted else 0) or cut['geometry_pairs'] != 51
                or set(cut['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(cut['unsat_batches'].values()) < 1):
            raise ValueError('first-flight verdict reader result or key retirement disagrees')
    routes = {'tag_mismatch': [], 'rng_error': ['generate'], 'writer_error': ['generate', 'write_handshake'],
              'send': ['generate', 'write_handshake', 'split']}
    for outcome, calls in routes.items():
        for storage in ('owned', 'empty'):
            cut = row['worker'][outcome + '_' + storage]
            if (cut['calls'] != calls or (outcome == 'send' and
                    (cut['endpoint'] != layout['response_frame'] or cut.get('wire_bytes') != 48)) or (outcome != 'send' and
                    (cut['endpoint'] != layout['worker_failure'] or cut.get('error') != 4))):
                raise ValueError('first-flight tag verdict and response eligibility disagree')
    frame = evidence[RESPONSE_FRAME]
    frame_image = frame['images'][name]
    replay = frame['common_machine_replay']
    symbol = replay['symbols']['frame']
    obligations = ('build_header.bytes', 'header_send.args', 'header_short.cursor', 'header_done.cursor',
                   'after_header.start', 'body_send.args', 'body_short.cursor', 'body_done.cursor')
    if (frame_image['elf_sha256'] != service or symbol['pc'] != layout['response_frame']
            or symbol['bytes'] != 268 or symbol['sha256'] != 'dd6c01387614f0c7faee31ce321d86b03cb09a8029c84f24bc7336757cd3cee4'
            or any(replay['proof_results'][k] != 'unsat' for k in obligations)):
        raise ValueError('first-flight response writer differs from the generic frame proof')
    check_image_report(service, replay, frame_image['machine_report_sha256'], 'first-flight response frame')
    return {'service_elf_sha256': service, 'service_proof_report_sha256': hashlib.sha256(gate.canonical(row)).hexdigest(),
            'proof_sha256': RECEIPTS[FIRST_FLIGHT_VERDICT], 'received_frame_report_sha256': handoff,
            'source_kernel_elf_sha256': cold['elf_sha256'], 'kernel_log_sha256': log_hash, 'cold_receipt_sha256': cold_hash,
            'statements_sha256': statements, 'snapshots_sha256': inputs['snapshots_sha256'],
            'key': 'second HKDF expand output', 'nonce': 0, 'associated_data_bytes': 32, 'ciphertext_bytes': 0,
            'received_tag_bytes': 16, 'cleared_key_bytes': 32, 'reader_return': layout['reader_return'],
            'matching_tag': states['match'], 'mismatching_tag': states['mismatch'], 'mismatch_worker_error': 4,
            'response_frame': layout['response_frame'], 'response_bytes': 48, 'response_header_hex': '00000030',
            'response_frame_report_sha256': frame_image['machine_report_sha256'],
            'scope': 'For the nonzero DH route, equality with the RFC 8439 tag returns the original peer. '
                     'A mismatch fails before response randomness. Sending also requires successful randomness, '
                     'a successful response writer and responder Split, normal cleanup and the stated memory and provider contracts. '
                     'The checked frame writer submits a prefix of the four-byte header and 48-byte reply under ordinary I/O.'}


def selected_second_flight_ingress(name, service, client, evidence, verdict, paths):
    proof = evidence[SECOND_FLIGHT_INGRESS]
    row = proof['services'][name]
    provided = proof['qualification_sha256']
    for path in (FIRST_FLIGHT_VERDICT, FIRST_FLIGHT_CLIENT, CLIENT_SECOND, CLIENT_OPEN, RESPONSE_FRAME, FRAMED_OWNER):
        if provided[Path(path).name] != RECEIPTS[path]:
            raise ValueError('second-flight ingress uses a different response or client qualification')
    if (row['elf_sha256'] != service or proof['client_elf_sha256'] != client
            or row['first_flight_verdict_row_sha256'] != verdict['service_proof_report_sha256']
            or row['frame_machine_report_sha256'] != verdict['response_frame_report_sha256']
            or row['header_hex'] != verdict['response_header_hex'] or row['reply_bytes'] != verdict['response_bytes']):
        raise ValueError('second-flight ingress uses a different selected client, service or writer report')
    cut = proof['reader_handoff']
    branch = 'CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH'
    required = {'start': '0x3835b4', 'reader': '0x384398', 'reader_return': '0x3837f0', 'body_stack_offset': 0x7e0,
                'declared_lengths_read': [1, 48], 'required_length': 48, 'peer_range': [0, 32], 'tag_range': [32, 48],
                'tag_branch_statement_sha256': evidence[CLIENT_OPEN]['theorem_statement_sha256'][branch]}
    if (cut != required or proof['observed_caller_cuts'] != [cut['start'], cut['reader']]
            or proof['syscall'] != 207 or proof['socket_operation'] != 'recvfrom(fd, base+cursor, length-cursor, 0, NULL, NULL)'
            or set(proof['native_cases']) != paths or any(set(c['unsat_batches']) != {'Z3', 'Bitwuzla'}
            or min(c['unsat_batches'].values()) < 1 for c in proof['native_cases'].values())):
        raise ValueError('second-flight client syscall, byte intervals or keyed reader disagree')
    errors = proof['errors']
    if (errors != {'zero_or_terminal_errno': [3, 2], 'zero_or_oversize_length': [4, 2],
                   'short_completed_body': [4, 2], 'epilogue': '0x383408', 'original_ret': '0x383428'}
            or set(proof['transitions']) != {'initialize', 'admitted', 'invalid', 'complete_exact'} |
                   {case + '/' + a + b for case in ('short', 'io_error', 'invalid_header') for a in '01' for b in '01'}):
        raise ValueError('second-flight client framing errors or ordinary return disagree')
    observations = {k[len(name)+1:]: v for k, v in proof['qemu'].items() if k.startswith(name + '/')}
    for cpu in ('max', 'cortex-a53'):
        for case, expected in (('exact', {'received_bytes': 52, 'result': 'channel'}),
                               ('eof_body', {'received_bytes': 35, 'result': [3, 2]}),
                               ('length_47', {'received_bytes': 51, 'result': [4, 2]}),
                               ('length_4294967295', {'received_bytes': 4, 'result': [4, 2]})):
            if observations.get(cpu + '/' + case) != expected:
                raise ValueError('second-flight native stream observation contradicts the selected response')
    return {'service_elf_sha256': service, 'client_elf_sha256': client, 'proof_sha256': RECEIPTS[SECOND_FLIGHT_INGRESS],
            'response_report_sha256': row['first_flight_verdict_row_sha256'], 'frame_report_sha256': row['frame_machine_report_sha256'],
            'syscall': proof['syscall'], 'socket_operation': proof['socket_operation'], 'native_paths': len(paths),
            'reader_handoff': cut, 'errors': errors, 'socket_cases': len(observations),
            'scope': 'Normal live Started client with valid memory and ordinary cleanup. The linked receiver reads '
                     'the next bytes of its own stream. Their equality with this service’s response requires faithful ordered delivery.'}


def selected_first_flight(name, service, client, evidence):
    sender, receiver = evidence[FIRST_FLIGHT_CLIENT], evidence[FIRST_FLIGHT_RESPONDER]['images'][name]
    stream, history, driver = (evidence[p] for p in (FLIGHT_STREAM, FLIGHT_HISTORY, QUERY_DRIVER))
    expected_paths = {
        '/'.join((part, mode, event, callbacks))
        for part in ('header', 'body') for mode in ('checked', 'direct')
        for event in ('progress', 'zero', 'eintr', 'table_error', 'other_error')
        for callbacks in (('installed',) if event in ('progress', 'zero') else ('installed', 'cold'))
    }
    cases = sender['native_cases']
    if (sender['client_elf_sha256'] != client or sender['previous_client_evidence_sha256'] != RECEIPTS[CLIENT_SECOND]
            or sender['header'] != '00000030' or sender['successful_endpoint'] != '0x3835b4'
            or sender['socket_operation'] != 'sendto(fd, suffix, remaining, MSG_NOSIGNAL, NULL, 0)'
            or set(cases) != expected_paths
            or any(set(c['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(c['unsat_batches'].values()) < 1
                   or c['obligations'] < 1 for c in cases.values())):
        raise ValueError('first-flight client image, wire, syscall or verified paths disagree')

    owner = FRAMED_OWNER if name == 'framed' else RESPONDER_OWNER
    received = receiver['receiver']
    receive_call = evidence[FIRST_FLIGHT_RECV]['images'][name]
    # Match the exact serialization used by the reader's native replay.
    receive_digest = hashlib.sha256(json.dumps(receive_call, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    if (receive_call['elf_sha256'] != service or receive_call['syscall'] != 207
            or receive_call['classified_return'] != {'header': '0xb064a8', 'body': '0xb06508'}
            or receive_call['raw_errno_inclusive'] != [1, 4095] or receive_call['interrupted_errno'] != 4
            or receiver['native_recv_sha256'] != RECEIPTS[FIRST_FLIGHT_RECV]
            or receiver['native_recv_report_sha256'] != receive_digest):
        raise ValueError('first-flight native recvfrom classifier, selected service or input disagrees')
    layout = {'offer_write_return': '0xb05a68', 'frame_capacity': 48, 'frame_entry': '0xb06440', 'reader_entry': '0xb06660', 'packet_offset': 992,
              'peer_bytes': 32, 'tag_offset': 32, 'tag_bytes': 16, 'nonce': 0, 'ad_bytes': 32,
              'output_capacity': 0, 'decrypt_entry': '0xb41eac'}
    if (receiver['elf_sha256'] != service or receiver['responder_owner_evidence_sha256'] != RECEIPTS[owner]
            or receiver['accepted_request_evidence_sha256'] != RECEIPTS[ACCEPTED_REQUEST]
            or receiver['offer_report_sha256'] != evidence[OFFER_WIRE]['profiles'][name]['complete_cli_sha256']
            or any(received.get(k) != v for k, v in layout.items())
            or receiver['short_lengths'] != [1, 47] or set(receiver['short_routes']) != {'0', '1'}
            or any(route['worker_error'] != 4 for route in receiver['short_routes'].values())
            or receiver['exact_frame']['reader'] != received['reader_entry'] or receiver['exact_frame']['endpoint'] != '0xb0ea80'
            or set(receiver['reader_cuts']) != {'none', 'zero', 'nonzero'}
            or any(set(c['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(c['unsat_batches'].values()) < 1
                   for c in receiver['reader_cuts'].values())):
        raise ValueError('first-flight receiver image, predecessor, framing or tag dispatch disagrees')

    inputs = stream['input_sha256']
    if (stream['verified_including_history_and_driver'] != 63
            or stream['runtime'] != '53 interleavings, 53 write prefixes, 52 incomplete reads, 47 short bodies, 7 invalid headers'
            or len(set(stream['rejected_controls'])) != 12
            or not {'dispatch_wrong_context', 'replace_tag_with_key_prefix', 'skip_partial_bytes',
                    'retry_terminal_write'}.issubset(stream['rejected_controls'])
            or any(inputs[n] != history['input_sha256']['proof/noise-packets/' + n]
                   for n in ('flight_history.rs', 'query_driver.rs'))
            or inputs['query_driver.rs'] != driver['inputs_sha256']['proof/noise-packets/query_driver.rs']
            or history['game_sha256'] != driver['game']['game_sha256']):
        raise ValueError('first-flight stream source, history, query driver or game disagrees')
    service_verdict = selected_first_flight_verdict(name, service, evidence)
    return {
        'client_elf_sha256': client, 'service_elf_sha256': service, 'frame_prefix_hex': sender['header'],
        'payload_bytes': 48, 'client_syscall': sender['socket_operation'], 'client_success_pc': sender['successful_endpoint'],
        'client_paths': len(cases), 'service_receiver': received, 'service_recvfrom_syscall': receive_call['syscall'],
        'native_recv_report_sha256': receive_digest, 'native_recv_sha256': RECEIPTS[FIRST_FLIGHT_RECV], 'game_sha256': history['game_sha256'],
        'source_verified': stream['verified_including_history_and_driver'],
        'service_tag_verdict': service_verdict,
        'client_response_ingress': selected_second_flight_ingress(name, service, client, evidence, service_verdict, expected_paths),
        'report_sha256': {p: RECEIPTS[p] for p in (FIRST_FLIGHT_CLIENT, FIRST_FLIGHT_RESPONDER, FLIGHT_STREAM)},
        'scope': 'The client submits its saved first flight. The responder consumes the bytes delivered on its own stream. '
                 'Identifying those bytes requires faithful prefix delivery. Relating its dispatch to the packet game '
                 'also requires a compatible context, public-output history and schedule.',
    }


def selected_receipt_hashes(name, service_cut, client, client_entry, evidence):
    proof = evidence[RESPONSE_DIGEST]
    domain = proof['input_lengths']
    if domain != {'min': 26, 'max': 61466, 'distinct': 61441} or proof['inputs_sha256'][NUMERICAL_SHA] != RECEIPTS[NUMERICAL_SHA]:
        raise ValueError('receipt SHA-256 proof uses a different ciphertext range or prerequisite')
    prior = evidence[NUMERICAL_SHA]['closed_theorems_sha256']
    helpers = proof['imported_hol_statement_sha256']
    for name_in_proof in ('CANDIDATE_SHA256_COMPRESS_BLOCKS', 'CANDIDATE_MEMSET_BOUNDED_ZERO',
                          'SHA256_MESSAGE_PADDED_RESULT', 'SHA256_DIGEST_VALUE', 'OWNED_DIGEST_RETURN'):
        if helpers[name_in_proof] != prior[name_in_proof]:
            raise ValueError('receipt SHA-256 helper differs from the numerical proof')
    expected = {(prefix, r) for prefix in ('no_prefix', 'with_prefix')
                for r in range(26 if prefix == 'no_prefix' else 0, 64)}
    result = {'proof_sha256': RECEIPTS[RESPONSE_DIGEST], 'ciphertext_lengths': domain}
    for role, profile, image, entry, ret, abi in (
            ('service', name, service_cut['elf_sha256'], '0xb07e10', '0xb05d8c', ('x0', 'x1', 'x2')),
            ('client', 'client', client, client_entry, '0x384348', ('x8', 'x0', 'x1'))):
        row = proof['profiles'][profile]
        if ((row['elf_sha256'], row['entry'], row['receipt_return']) != (image, entry, ret)
                or tuple(row['abi'][k] for k in ('destination', 'ciphertext', 'length')) != abi
                or (role == 'service' and row['entry_bytes_sha256'] != service_cut['linked_hash_sha256'])):
            raise ValueError('receipt SHA-256 numerical proof selects a different image, entry or call')
        seen = set()
        for path, residue, claims, z3, bitwuzla in row['length_partitions']:
            if path not in row['native_traces'] or min(claims, z3, bitwuzla) <= 0:
                raise ValueError('unverified receipt SHA-256 length partition')
            seen.add((path.partition('/')[0], residue))
        if seen != expected or len(row['length_partitions']) != len(expected):
            raise ValueError('incomplete receipt SHA-256 length coverage')
        result[role] = {'elf_sha256': image, 'entry': entry, 'return_to_caller': ret,
                        'code_sha256': row['entry_bytes_sha256'], 'length_partitions': len(seen)}
    return result


def selected_client_response_open(name, service, client, layout, evidence):
    proof = evidence[CLIENT_RESPONSE_OPEN]
    prior = evidence[CLIENT_OPEN]
    complete = evidence[COMPLETE_OPEN]
    archive = evidence[TRANSCRIPT_KERNEL]
    expected_call = {'from_complete_frame': layout['complete_frame'], 'open': layout['public_open'],
                     'return': layout['open_return'], 'receive_key_in_awaiting': 40, 'nonce': 0,
                     'ad_bytes': 0, 'tag_bytes': 16, 'payload_counter': 1,
                     'wire_range': [26, 61466], 'payload_range': [10, 61450]}
    if (proof['client_elf_sha256'] != client or prior['selected_elf_sha256'] != client
            or proof['service_elf_sha256'][name] != service or complete['images'][name]['elf_sha256'] != service
            or archive['candidate_elf_sha256'] != proof['service_elf_sha256']['original']
            or proof['call'] != expected_call
            or any(proof['input_sha256'].get(k) != RECEIPTS[k] for k in
                   (CLIENT_OPEN, COMPLETE_OPEN, CLIENT_APPLICATION_VERDICT, TRANSCRIPT_KERNEL))):
        raise ValueError('client response open selects a different ELF, receive key, frame or provider call')
    symbols = proof['symbols']
    for k in ('client_open', 'client_decrypt', 'client_detached_decrypt', 'client_stream_apply', 'client_snow_cipher_set',
              'memcpy', 'memset', 'chacha_apply', 'chacha_block', 'poly_key', 'poly_proc', 'poly_block', 'poly_finalize',
              'poly_final', 'aead_stream_drop', 'client_tag_byte'):
        if symbols.get(k) != prior['verified_symbols'][k]:
            raise ValueError('client response open selects different native code')
    if symbols['client_open']['pc'] != expected_call['open']:
        raise ValueError('client response open selects a different entry')
    for k, row in complete['common_results']['native_symbols'].items():
        source = 'client_tag_byte' if k == 'dalek_black_box' else k
        if source in symbols and any(row[f] != symbols[source][f] for f in ('bytes', 'sha256')):
            raise ValueError('client response open imported arithmetic bytes differ')
    statements = {k: archive['all_statements_sha256'][k] for k in (
        'CANDIDATE_CHACHA20_BULK_SUBROUTINE', 'CANDIDATE_CHACHA20_BLOCK', 'CANDIDATE_POLY1305_PROC_BLOCK',
        'CANDIDATE_POLY1305_FINAL', 'POLY1305_FULL_BLOCK_MAC')}
    statements['CANDIDATE_MUSL_MEMCPY'] = complete['common_results']['statements_sha256']['CANDIDATE_MUSL_MEMCPY']
    for k in ('CLIENT_SNOW_DECRYPT_KEY_DERIVATION', 'CLIENT_AEAD_VERIFY_AND_ROUTE'):
        statements[k] = prior['theorem_statement_sha256'][k]
    if proof['hol_statement_sha256'] != statements:
        raise ValueError('client response open arithmetic statement differs')
    required = {'public/tag_match', 'public/tag_difference', 'chacha/zero_bulk',
                *(f'poly/{k}/{b}' for k in ('empty_ad_entry', 'full_block_induction') for b in (0, 1)),
                *(f'poly/tail/{r}' for r in range(16)), *(f'chacha/tail/{r}' for r in range(64))}
    if (set(proof['trace']) != required
            or any(set(r['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(r['unsat_batches'].values()) < 1
                   or min(r['instructions'], r['obligations']) < 1 for r in proof['trace'].values())):
        raise ValueError('client response open lacks an authentication, payload or length case')
    cases = dict.fromkeys(('accept', 'tag', 'ciphertext', 'key', 'nonce', 'associated_data'), 77)
    if (proof['executed'] != {'max': cases, 'cortex-a53': cases}
            or set(proof['controls']) != {'substitute_nonce', 'copy_private_destination', 'use_counter_zero_for_plaintext',
                'wrong_block_countdown', 'authenticate_ad_length_twice', 'return_key_byte_without_ciphertext_xor',
                'suppress_authentic_result', 'retire_with_different_constant'}):
        raise ValueError('client response open native execution or mutation controls differ')
    return {'proof_sha256': RECEIPTS[CLIENT_RESPONSE_OPEN], 'client_elf_sha256': client, 'service_elf_sha256': service,
            **expected_call, 'hol_statement_sha256': statements, 'symbolic_cases': len(required),
            'composition': proof['composition'], 'scope': proof['scope']}


def selected_application_receipt(name, service, client, evidence):
    receiver = evidence[SERVICE_RECEIPT]
    sender, adapter = (evidence[k] for k in (CLIENT_APPLICATION_VERDICT, CLIENT_APPLICATION_SOURCE))
    ingress = evidence[SECOND_FLIGHT_INGRESS]
    frame = evidence[RESPONSE_FRAME]
    service_cut = receiver['images'][name]
    client_profile = sender['services'][name]
    frame_row = frame['images'][name]
    if (sender['client_elf_sha256'] != client or ingress['client_elf_sha256'] != client
            or evidence[CLIENT_RECEIPT]['predecessor']['images'][name] != service
            or client_profile != ingress['services'][name] or client_profile['elf_sha256'] != service
            or service_cut['elf_sha256'] != service or frame_row['elf_sha256'] != service
            or client_profile['frame_machine_report_sha256'] != service_cut['frame_machine_report_sha256']
            or service_cut['frame_machine_report_sha256'] != frame_row['machine_report_sha256']):
        raise ValueError('application receipt selects a different client, service or response frame')
    check_image_report(service, frame['common_machine_replay'], frame_row['machine_report_sha256'], 'application receipt frame')
    sources = sender['source_inputs_sha256']
    if (sender['source_adapter_sha256'] != RECEIPTS[CLIENT_APPLICATION_SOURCE]
            or sender['incoming_application_proof_sha256'] != RECEIPTS[CLIENT_RECEIPT]
            or any(sources[k] != RECEIPTS[k] for k in (CLIENT_APPLICATION_SOURCE, CLIENT_RECEIPT, SECOND_FLIGHT_INGRESS))
            or adapter['verified_including_dependencies'] != 150 or len(set(adapter['rejected_controls'])) != 4
            or adapter['parser_sha256'] != sources['tee/boundary/src/records.rs']
            or adapter['parser_sha256'] != adapter['staged_sources']['proof/noise-packets/records.rs']
            or adapter['adapter_sha256'] != sources['proof/model-decoder/client_application_verdict.rs']
            or adapter['source_checker_sha256'] != sources['proof/model-decoder/check_client_application_verdict_source.py']
            or adapter['staged_sources']['proof/noise-packets/application_lane.rs'] != sources['proof/noise-packets/application_lane.rs']):
        raise ValueError('application receipt private validator, protected decision or predecessor differs')
    layout = sender['geometry']
    if layout != {'complete_frame': '0x3842d8', 'public_open': '0x5137d0', 'open_return': '0x3857a0',
                  'validated_or_rejected': '0x384314', 'sha256': '0x38efa4', 'receipt_attempt': '0x382964',
                  'caller_ret': '0x38420c'}:
        raise ValueError('application receipt client open, hash or attempt location differs')
    decisions = sender['native_decisions']
    accepted = {'complete', 'status', 'complete/receipt_io_error', 'status/receipt_io_error'}
    rejected = {'too_short', 'too_long', 'tag_reject', 'wrong_count', 'kind', 'reserved_status', 'error_body',
                *('id' + str(i) for i in range(8))}
    write_steps = sender['receipt_write_steps']
    if (set(decisions) != accepted | rejected or len(write_steps) != 32 or set(write_steps) != set(ingress['native_cases'])
            or any(set(v['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(v['unsat_batches'].values()) < 1
                   for v in (*decisions.values(), *write_steps.values(), sender['awaiting_owner']))
            or any(v['public_calls'] != (['sha256(ciphertext)', 'write_frame(digest,32)'] if k in accepted else [])
                   for k, v in decisions.items())):
        raise ValueError('application receipt decision emits a different public attempt')
    observations = {k.split('/', 1)[1]: v for k, v in sender['qemu'].items() if k.startswith(name + '/')}
    for case, status, error, attempted in ([('complete', 0, None, True), ('empty', 0, None, True), ('maximum', 0, None, True),
            ('too_short', None, 4, False), ('bad_tag', None, 1, False), ('receipt_io_error', None, 3, True)]
            + [('status_' + str(i), i, None, True) for i in (1, 2, 3)]
            + [(case, None, 2, False) for case in ('wrong_type', 'reserved_status', 'error_with_body',
                                                   *('wrong_id_' + str(i) for i in range(8)))]):
        if observations.get(case) != {'attempted': attempted, 'receipt_bytes': 36 if error is None else 0,
                                      'private_error': error, 'private_status': status}:
            raise ValueError('application receipt client private result or public socket observation disagrees')

    provider = evidence[NUMERICAL_SHA]['closed_theorems_sha256']['OWNED_DIGEST_BLOCK_MESSAGE']
    if (any(receiver['predecessor_sha256'][k] != RECEIPTS[k] for k in (RESPONSE_FRAME, ACCEPTED_REQUEST, FIRST_FLIGHT_RECV, NUMERICAL_SHA))
            or service_cut['aligned_hash_statement_sha256'] != provider
            or service_cut['linked_hash_sha256'] != '89f7aa1fd5a44010889dfa14115ecb9a5bb39da0851c8aeba1f58261b0dfbf0e'):
        raise ValueError('application receipt service selects a different frame reader or digest provider')
    events = ['write_frame', 'read_frame', 'sha256', 'compare_32_bytes']
    service_cases = service_cut['cases']
    if (set(service_cases) != {'write_error', 'read_error', 'short', 'match', 'mismatch'}
            or any(service_cases[k]['events'] != events[:n] for k, n in (
                   ('write_error', 1), ('read_error', 2), ('short', 3), ('match', 4), ('mismatch', 4)))
            or any(set(v['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(v['unsat_batches'].values()) < 1
                   for v in service_cases.values())):
        raise ValueError('application receipt service length or digest decision disagrees')
    replay = service_cut['native_replay']
    if (replay['elf_sha256'] != service or replay['entry'] != '0xb05d78'
            or set(replay['profiles']) != {'max', 'cortex-a53'}
            or any((p['worker_cases'], p['accepted'], p['mismatching_receipt_byte_positions'],
                    p['invalid_reported_lengths'], p['short_and_near_capacity_residues_each']) != (171, 134, 32, 5, 64)
                   for p in replay['profiles'].values())):
        raise ValueError('application receipt selected service native replay disagrees')
    return {'service_elf_sha256': service, 'client_elf_sha256': client, 'client_cuts': layout,
            'client_verdict_sha256': RECEIPTS[CLIENT_APPLICATION_VERDICT], 'protected_source_sha256': RECEIPTS[CLIENT_APPLICATION_SOURCE],
            'production_parser_sha256': adapter['parser_sha256'], 'service_verdict_sha256': RECEIPTS[SERVICE_RECEIPT],
            'service_report_sha256': hashlib.sha256(gate.canonical(service_cut)).hexdigest(),
            'frame_machine_report_sha256': frame_row['machine_report_sha256'], 'service_linked_hash_sha256': service_cut['linked_hash_sha256'],
            'native_client_response_open': selected_client_response_open(name, service, client, layout, evidence),
            'numerical_receipt_hashes': selected_receipt_hashes(name, service_cut, client, layout['sha256'], evidence),
            'aligned_provider_statement_sha256': provider, 'receipt_header_hex': '00000020', 'receipt_digest_bytes': 32,
            'service_accept': '0xb05da4', 'service_protocol_error': 4, 'authenticated_invalid_private_error': 2,
            'receipt_write_private_io_error': 3, 'valid_nonzero_status_attempts_receipt': True,
            'scope': 'Both endpoints hash the entire admitted response ciphertext under the numerical proof memory and call '
                     'preconditions. The client decision uses its verified fresh receive key, tag comparison and plaintext. Matching it to a remote '
                     'service requires the protected endpoint, key and delivery correspondence.'}


def checked_request_seal(sealing, evidence):
    opener, archive = evidence[CLIENT_RESPONSE_OPEN], evidence[TRANSCRIPT_KERNEL]
    if sealing['parents_sha256'] != {p: RECEIPTS[p] for p in (CLIENT_RESPONSE_OPEN, TRANSPORT, TRANSCRIPT_KERNEL)}:
        raise ValueError('client request seal selects different numerical proof predecessors')
    statements = {k: opener['hol_statement_sha256'][k] for k in (
        'CANDIDATE_CHACHA20_BULK_SUBROUTINE', 'CANDIDATE_CHACHA20_BLOCK', 'CANDIDATE_POLY1305_PROC_BLOCK',
        'CANDIDATE_MUSL_MEMCPY', 'POLY1305_FULL_BLOCK_MAC')}
    statements.update({k: archive['all_statements_sha256'][k] for k in (
        'CANDIDATE_MEMSET_BOUNDED_ZERO', 'CANDIDATE_POLY1305_FINAL_WRAPPER', 'CANDIDATE_POLY1305_KEY')})
    if sealing['hol_statement_sha256'] != statements:
        raise ValueError('client request seal arithmetic statements differ')
    symbols = ('memcpy', 'memset', 'poly_proc', 'poly_key', 'poly_block', 'poly_finalize', 'poly_final',
               'chacha_apply', 'chacha_block', 'aead_stream_drop', 'client_stream_apply', 'client_snow_cipher_set',
               'client_writer_seal', 'client_snow_encrypt', 'client_detached_encrypt')
    if sealing['symbols'] != {k: evidence[CLIENT_OPEN]['verified_symbols'][k] for k in symbols}:
        raise ValueError('client request seal selects different linked arithmetic or adapter bytes')
    # These are the Snow obligations shared by both encryptors. The remaining
    # service queries cover its memcpy implementation, which has a separate HOL leaf here.
    service = evidence[TRANSPORT]['same_image_replay']
    copy_groups = {'start_tail', 'start_loop', 'step_exit', 'step_repeat', 'tail'}
    expected = {k: v for k, v in service['results'].items()
                if not k.startswith('small_') and k.split('.')[0] not in copy_groups}
    traces = {'public/exact_count', 'public/wrong_count', 'chacha/block_zero_key', 'chacha/zero_bulk', 'chacha/drop_stream',
              *(f'chacha/payload_tail/{r}' for r in range(64))}
    controls = set(service['rejected']) - {'wrong_small_payload_tail', 'lose_byte_in_tiny_copies',
                                            'misplace_large_final_pair', 'retire_half_a_loop'}
    controls.update(('return_plaintext_from_adapter', 'retire_with_wrong_pointer'))
    if (sealing['snow_queries'] != expected or set(sealing['traces']) != traces or set(sealing['controls']) != controls
            or any(set(r['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(r['unsat_batches'].values()) < 1
                   for r in sealing['traces'].values())):
        raise ValueError('client request seal native execution or mutation controls differ')
    runs = sealing['executed']
    lengths = sorted(set(range(9, 193)) | {255, 256, 257, 1023, 1024, 1025, 16383, 16384, 16385,
                                           16400, 16401, 61448, 61449})
    if (set(runs) != {'max', 'cortex-a53'} or runs['max'] != runs['cortex-a53']
            or (runs['max']['cases'], runs['max']['lengths'], runs['max']['chacha_remainders'],
                runs['max']['poly_remainders']) != (211, lengths, 64, 16)):
        raise ValueError('client request seal native RFC 8439 vectors differ')
    return {**sealing['interface'], 'hol_statement_sha256': statements, 'snow_queries': len(expected),
            'symbolic_cases': len(traces), 'vectors_per_cpu': runs['max']['cases']}


def selected_native_transport_handoff(name, service, client, model, evidence):
    sender, receiver, sealing = (evidence[k] for k in (CLIENT_HANDOFF, SERVICE_HANDOFF, CLIENT_REQUEST_SEAL))
    split, opener = evidence[CLIENT_SECOND], evidence[CLIENT_RESPONSE_OPEN]
    service_images = {k: row['elf_sha256'] for k, row in evidence[APPLICATION]['images'].items()}
    loader = evidence[OWNED_LOADER]
    if (service_images[name] != service or sender['reference_service_elf_sha256'] != service_images
            or sealing['service_elf_sha256'] != service_images or opener['service_elf_sha256'] != service_images
            or {k: row['elf_sha256'] for k, row in receiver['profiles'].items()} != service_images
            or sender['client_elf_sha256'] != client or sealing['client_elf_sha256'] != client
            or split['client_elf'] != client or opener['client_elf_sha256'] != client):
        raise ValueError('transport handoff selects different client or service images')
    if (loader['images'][name]['elf_sha256'] != service or loader['model'] != model
            or loader['model_record_sha256'] != evidence[APPLICATION]['inputs_sha256'][QWEN]):
        raise ValueError('transport handoff selects a different application model')

    def pins(*paths):
        return {Path(path).name: RECEIPTS[path] for path in paths}

    owner_path = RESPONDER_OWNER if name == 'original' else FRAMED_OWNER
    owner, row = evidence[owner_path], receiver['profiles'][name]
    if (sender['predecessor_sha256'] != pins(CLIENT_SECOND, CLIENT_RESPONSE_OPEN, CLIENT_APPLICATION_VERDICT)
            or sender['split_kernel'] != split['native_hol']
            or sender['response_statement_sha256'] != opener['hol_statement_sha256']
            or receiver['predecessor_sha256'] != pins(RESPONDER_OWNER, FRAMED_OWNER, COMPLETE_OPEN, RESPONSE_RECORD,
                TRANSPORT, RESPONSE_FRAME, ACCEPTED_SOCKET, SERVICE_RECEIPT, RESPONSE_DIGEST)
            or row['origin_sha256'] != RECEIPTS[owner_path] or owner['service_elf'] != service
            or row['owner_steps'] != owner['trace']['steps']
            or row['cipher_table_sha256'] != (owner if name == 'original' else owner['native_bindings'])['cipher_table_sha256']):
        raise ValueError('transport handoff selects different Split, cipher table or predecessor proofs')
    report_fields = (('open_report_sha256', COMPLETE_OPEN, 'proof_report_sha256'),
                     ('record_report_sha256', RESPONSE_RECORD, 'machine_report_sha256'),
                     ('seal_report_sha256', TRANSPORT, 'static_report_sha256'),
                     ('response_frame_sha256', RESPONSE_FRAME, 'machine_report_sha256'))
    for field, path, key in report_fields:
        proof = evidence[path]['images'][name]
        if proof['elf_sha256'] != service or row[field] != proof[key]:
            raise ValueError('transport handoff selects a different service open, record, seal or frame report')
    service_receipt = evidence[SERVICE_RECEIPT]['images'][name]
    digest = evidence[RESPONSE_DIGEST]['profiles'][name]
    if (digest['elf_sha256'] != service or service_receipt['elf_sha256'] != service
            or row['receipt_digest_provider_sha256'] != digest['entry_bytes_sha256']
            or row['receipt_digest_provider_sha256'] != service_receipt['linked_hash_sha256']
            or row['response_frame_sha256'] != service_receipt['frame_machine_report_sha256']):
        raise ValueError('transport handoff selects a different response digest or receipt')

    request_seal = checked_request_seal(sealing, evidence)
    layout, abi, interface = sender['layout'], receiver['abi'], sealing['interface']
    directions = (layout['request_key'], layout['response_key'], abi['receive_key'], abi['send_key'], interface['key_direction'])
    if (directions != ('initiator Split T1', 'initiator Split T2', 'T1', 'T2', 'T1')
            or (layout['send_key_in_established'], layout['receive_key_in_established'], layout['receive_key_in_awaiting'],
                layout['ID_in_awaiting']) != (0, 32, 40, 0)
            or any(type(record[k]) is not int or record[k] != 0
                   for record in (layout, abi, interface, opener['call']) for k in ('nonce', 'ad_bytes'))
            or (interface['one_time_key_counter'], interface['payload_counter']) != (0, opener['call']['payload_counter'])):
        raise ValueError('transport handoff has inconsistent Split directions, key slots, nonce or associated data')
    if ((layout['main_connect'], layout['connect'], layout['main_request'], layout['effects_request']) !=
            ('0x38a8ec', '0x382a44', '0x38aa98', '0x383ef8')
            or (layout['seal_call'], layout['public_seal'], layout['seal_return'], layout['snow_encrypt']) !=
               ('0x3840b0', '0x5138c8', '0x3840b4', '0x5149b8')
            or (interface['caller'], interface['call_instruction'], interface['entry'], interface['return_to'], interface['snow_entry']) !=
               ('0x38408c', layout['seal_call'], layout['public_seal'], layout['seal_return'], layout['snow_encrypt'])
            or (interface['cipher_set'], interface['detached'], interface['payload_stream'], interface['after_encrypt']) !=
               (opener['symbols']['client_snow_cipher_set']['pc'], '0x51711c', opener['symbols']['client_stream_apply']['pc'], '0x51393c')
            or (layout['open_call'], layout['public_open'], layout['open_return']) != ('0x38579c', '0x5137d0', '0x3857a0')
            or (layout['public_open'], layout['open_return']) != (opener['call']['open'], opener['call']['return'])
            or (layout['cli_ID_address'], layout['cli_ID_hex'], layout['sendto'], layout['recvfrom']) !=
               ('0x22dd30', '0000000000000000', 206, 207)):
        raise ValueError('transport handoff selects a different client caller, crypto entry or return')
    if ((abi['request_open_call'], abi['public_request_open'], abi['request_open_return']) !=
            ('0xb08044', '0xb41eac', '0xb08048')
            or owner['trace']['callees'][-1] != abi['public_request_open'] + '/' + abi['request_open_return']
            or (abi['response_seal_call'], abi['public_response_seal'], abi['response_seal_return']) !=
               ('0xb0e364', '0xb42330', '0xb0e368')
            or abi['public_response_seal'] != evidence[TRANSPORT]['same_image_replay']['linked_layout']['aead_noise_encrypt']['pc']
            or (abi['response_writer'], abi['receipt_reader'], abi['receipt_hash'], abi['receipt_accept'],
                abi['receipt_protocol_error']) != ('0xb05d28', '0xb05d6c', '0xb05d88', '0xb05da4', 4)):
        raise ValueError('transport handoff selects a different service caller, crypto entry or receipt')
    if (layout['request_wire_range'] != [25, 61465] or abi['received_request_wire_bytes'] != [25, 16417]
            or sealing['lengths'] != {'minimum_plaintext': 9, 'maximum_plaintext': 61449, 'tag_bytes': 16,
                                     'minimum_wire_body': 25, 'maximum_wire_body': 61465}
            or layout['response_wire_range'] != [26, 61466] or abi['sent_response_wire_bytes'] != layout['response_wire_range']
            or opener['call']['wire_range'] != layout['response_wire_range']):
        raise ValueError('transport handoff selects different request or response record lengths')

    service_modes = ('short_request', *(f'bad_magic_{i}' for i in range(4)), 'bad_budget', 'utf8_error', 'chat_error',
                     'completed', 'cancelled', 'overcount')
    outcomes = ('match', 'short', *(f'mismatch_{i}' for i in range(4)))
    expected_ends = {f'{mode}/{end}': '0xb05da4' if end == 'match' else '0xb05d38'
                     for mode in service_modes for end in outcomes}
    expected_ends.update({'auth_failure/unreached': '0xb05d38', 'invalid_type/unreached': '0xb05d38'})
    if ({k: v['end'] for k, v in row['cuts'].items()} != expected_ends or
            any(v['native_steps'] <= 0 for v in row['cuts'].values()) or len(row['semantic_controls']) != 14):
        raise ValueError('transport handoff service continuation or receipt verdicts differ')
    client_cuts = {'response/open', *(f'cli/{k}' for k in ('consumed', 'empty', 'drop_only', 'release_only', 'drop_and_release')),
                   *(f'request/{k}' for k in ('empty', 'scalar', 'vector', 'bad_seal_count')),
                   *(f'copy/{k}/{last}' for k in ('scalar', 'vector') for last in (0, 1)),
                   *(f'setup/{k}' for k in ('request_body', 'response_header', 'accepted_length', 'invalid_length'))}
    client_cuts.update(f'{phase}/{mode}/{event}/{callbacks}' for phase in
                       ('request_header', 'request_body', 'response_header', 'response_body') for mode in ('checked', 'direct')
                       for event in ('progress', 'zero', 'eintr', 'table_error', 'other_error')
                       for callbacks in (('installed',) if event in ('progress', 'zero') else ('installed', 'cold')))
    if (set(sender['cuts']) != client_cuts or len(sender['controls']) != 11 or
            any(set(v['unsat_batches']) != {'Z3', 'Bitwuzla'} or min(v['unsat_batches'].values()) < 1
                for v in sender['cuts'].values())):
        raise ValueError('transport handoff client execution coverage differs')
    return {
        'client_elf_sha256': client, 'service_elf_sha256': service, 'model': model,
        'model_record_sha256': loader['model_record_sha256'],
        'client': {'proof_sha256': RECEIPTS[CLIENT_HANDOFF], 'split_proof_sha256': RECEIPTS[CLIENT_SECOND],
                   'request_seal_proof_sha256': RECEIPTS[CLIENT_REQUEST_SEAL], 'response_open_proof_sha256': RECEIPTS[CLIENT_RESPONSE_OPEN],
                   **layout, 'symbolic_cases': len(sender['cuts']), 'request_seal': request_seal},
        'service': {'proof_sha256': RECEIPTS[SERVICE_HANDOFF], 'split_owner_proof_sha256': row['origin_sha256'],
                    'open_report_sha256': row['open_report_sha256'], 'seal_report_sha256': row['seal_report_sha256'],
                    'response_frame_sha256': row['response_frame_sha256'], **abi, 'native_cases': len(row['cuts'])},
        'scope': 'First request and response after an accepted Split. The two endpoint executions require matching '
                 'Split keys, ordinary successful callees and ordered delivery on the selected connection.',
    }


def selected_paired_sessions(name, service, client, model, evidence):
    peers = evidence[PAIRED_PEERS]
    inference = evidence[PAIRED_MODEL]
    images = {key: row['elf_sha256'] for key, row in evidence[APPLICATION]['images'].items()}
    for report in (peers, inference):
        if (report['service_sha256'] != images or images[name] != service
                or report['client_sha256'] != client or report['model_sha256'] != model['packed_weights']['sha256']):
            raise ValueError('paired sessions select different service, client or model artifacts')
    if peers['tools_sha256'] != inference['tools_sha256'] or peers['input_sha256'] != inference['input_sha256']:
        raise ValueError('paired sessions use different replay tools or inputs')

    request_id = bytes.fromhex(evidence[CLIENT_HANDOFF]['layout']['cli_ID_hex'])
    if (request_id != bytes(8) or set(peers['schedules']) != {'max', 'cortex-a53'}
            or set(inference['schedules']) != {'max'} or set(inference['schedules']['max']) != {'model-answer'}):
        raise ValueError('paired sessions disagree with the selected client ID or CPU coverage')

    def check_results(run, verdict, statuses, answer=b''):
        if set(run['peers']) != set(images):
            raise ValueError('paired sessions omit a peer')
        for profile, status in statuses.items():
            row = run['peers'][profile]
            expected = None if status is None else (b'\x02' + request_id + bytes([status]) + answer).hex()
            if (row['service_verdict'] != verdict or row['private_response_hex'] != expected
                    or row['client_private_status'] != status or row['client_authentication_error'] is not (status is None)):
                raise ValueError('paired sessions disagree with the observed private record or service receipt')

    for runs in peers['schedules'].values():
        if set(runs) != {'honest', 'cross-response', 'cross-receipt'}:
            raise ValueError('paired sessions omit a routing case')
        statuses = {'original': 2, 'framed': 1}
        check_results(runs['honest'], 'ff', statuses)
        check_results(runs['cross-receipt'], '04', statuses)
        check_results(runs['cross-response'], '03', dict.fromkeys(images))
    answer = model['completed_response'].encode('utf-8')
    model_run = inference['schedules']['max']['model-answer']
    check_results(model_run, 'ff', dict.fromkeys(images, 0), answer)
    return {'protocol_replay_sha256': RECEIPTS[PAIRED_PEERS], 'inference_replay_sha256': RECEIPTS[PAIRED_MODEL],
            'client_elf_sha256': client, 'service_elf_sha256': service, 'paired_images': images,
            'weights_sha256': inference['model_sha256'], 'selected_model_run': model_run['peers'][name],
            'scope': 'Seven paired local QEMU schedules starting with approved peer inputs on AF_UNIX sockets.'}


# Inputs common to the staged callback proof and the qualified application.
CALLBACK_SOURCES = ('tee/producer/src/lib.rs', 'tee/boundary/src/composition.rs',
                    'src/text.rs', 'src/generation.rs', 'src/generation_verified.rs')


def archived_header(report, schedule, profile):
    relay = report['schedules']['max'][schedule]['relay']
    reads = [r for r in relay if r.get('phase') == 'response' and r.get('read') == profile]
    writes = [r for r in relay if r.get('phase') == 'response'
              and r.get('from') == profile and r.get('deliver_to') == profile]
    if len(reads) != 1 or len(writes) != 1:
        raise ValueError('committed header requires one addressed response read and delivery')
    frame = bytes.fromhex(reads[0]['frame'])
    sizes = writes[0]['write_sizes']
    length = int.from_bytes(frame[:4], 'big')
    if (len(frame) != 4 + length or not 26 <= length <= 61466
            or any(type(n) is not int or n <= 0 for n in sizes) or sum(sizes) != len(frame)):
        raise ValueError('committed header archive has inconsistent frame or transfer sizes')
    cuts = []
    remaining = 4
    for n in sizes:
        cut = min(n, remaining)
        cuts.append(cut)
        remaining -= cut
        if remaining == 0:
            break
    return [frame[:4].hex(), cuts]


def archived_header_caps(projection, coverage, commitment):
    caps = {}
    for phase, levels in coverage.items():
        hits = {}
        for profile, rows in projection.items():
            chunks = [header[:2 * cuts[0]] if phase == 'first_accepted_chunk' else header for header, cuts in rows]
            hits[profile] = sum(commitment.startswith(chunk) for chunk in chunks)
        observed_misses = len(projection['framed']) - hits['framed']
        upper = {}
        for level, bound in levels.items():
            actual, reference = bound['actual_total'], bound['reference_total']
            projected = (actual * (reference - hits['original']) + bound['tv_upper_numerator']) // reference
            upper[level] = min(actual, projected)
            if upper[level] < observed_misses:
                raise ValueError('archived header misses exceed their coverage bound')
        caps[phase] = {'reference_hits': hits['original'], 'held_out_misses': observed_misses, 'miss_upper': upper}
    return caps


def selected_packet_bootstrap(evidence, service, client):
    context = evidence[PACKET_CONTEXT]
    packet = evidence[LENGTH_DUMMY]['packet']
    risk = evidence[PACKET_RISK]['packet']
    if context['parents_sha256'] != {key: RECEIPTS[key] for key in (PACKET_RISK, LENGTH_DUMMY)}:
        raise ValueError('context origin selects different packet prerequisites')
    if (context['erased_game_sha256'] != packet['game_sha256'] or context['erased_game_sha256'] != risk['game_sha256']
            or context['tool_sha256'] != packet['tool_sha256'] or context['library_sha256'] != packet['library_sha256']):
        raise ValueError('context origin selects a different packet game or prover')
    retained = evidence[RETAINED_DRIVER]
    driver_path = 'proof/ideal-attestation/middle_packet_reduction.rs'
    if (retained['restored_original_driver_source_sha256'] != evidence[MIDDLE_PACKET]['inputs_sha256'][driver_path]
            or retained['inputs_sha256'][driver_path] != retained['restored_original_driver_source_sha256']):
        raise ValueError('retained scheduler uses a different executable packet driver')
    boot = evidence[PUBLIC_BOOTSTRAP]
    if (boot['selected_game_sha256'] != context['erased_game_sha256']
            or boot['inputs_sha256']['proof/ideal-attestation/packet_environment.rs'] !=
            evidence[MIDDLE_PACKET]['inputs_sha256']['proof/ideal-attestation/packet_environment.rs']):
        raise ValueError('public bootstrap selects a different context game or packet adapter')
    reached = evidence[REACHED_APPLICATION]
    stage = reached['staged_experiment_sha256']
    setup_article = 'proof/ideal-attestation/public_context_bootstrap.rs'
    entry = 'proof/ideal-attestation/header_public_groups.rs'
    header_proof = 'proof/noise-packets/header_deadline_profile.rs'
    predecessor = retained['staged_experiment_sha256']
    if (reached['selected_game_sha256'] != boot['selected_game_sha256']
            or stage.get(setup_article) != boot['staged_experiment_sha256'][setup_article]
            or reached['restored_staged_proof_sha256'] != {header_proof: predecessor[header_proof]}
            or header_proof not in stage or entry not in stage
            or any(stage.get(path) != pin for path, pin in predecessor.items() if path not in (entry, header_proof))):
        raise ValueError('reached application selects different compiled setup or continuation')
    multi = evidence[MULTI_SETUP]
    issuance = evidence[ISSUANCE_REFINEMENT]
    if (issuance['selected_game_sha256'] != multi['selected_game_sha256'] or issuance['tools_sha256'] != multi['tools_sha256']
            or issuance['inputs_sha256']['proof/ideal-attestation/multi_context_setup.rs'] !=
               multi['inputs_sha256']['proof/ideal-attestation/multi_context_setup.rs']
            or issuance['inputs_sha256']['proof/ideal-attestation/joint_environment.rs'] !=
               multi['staged_experiment_sha256']['proof/ideal-attestation/joint_environment.rs']):
        raise ValueError('issuer query refinement selects a different public game, adaptive loop or ideal interface')
    coupling = evidence[ISSUANCE_COUPLING]
    overlap = evidence[HEADER_OVERLAP]
    if (coupling['selected_game_sha256'] != issuance['selected_game_sha256']
            or coupling['tools_sha256'] != issuance['tools_sha256']
            or coupling['staged_sources_sha256']['refinement.rs'] != issuance['staged_sha256']['refinement.rs']
            or coupling['staged_sources_sha256']['issuer_overlap.rs'] != overlap['inputs_sha256']['proof/ideal-attestation/header_overlap.rs']
            or coupling['strict_query_driver'] != issuance['strict_query_driver']
            or coupling['strict_prerequisites'] != issuance['strict_addressed_prerequisites']):
        raise ValueError('issuer feedback bound selects a different experiment, stateful driver or overlap theorem')
    sampler = evidence[CAUSAL_ISSUER_SAMPLER]
    if (sampler['selected_game_sha256'] != coupling['selected_game_sha256']
            or sampler['strict_prerequisites'] != coupling['strict_prerequisites']
            or sampler['strict_query_driver'] != coupling['strict_query_driver'] or sampler['tools_sha256'] != coupling['tools_sha256']
            or not {'sampler.rs', 'bound.rs', 'likelihood.rs', 'exposure.rs'}.issubset(sampler['staged_sha256'])):
        raise ValueError('causal issuer sampler selects a different public experiment or stateful driver')
    setup_stage = boot['staged_experiment_sha256']
    multi_stage = multi['staged_experiment_sha256']
    multi_article = 'proof/ideal-attestation/multi_context_setup.rs'
    if (multi['selected_game_sha256'] != boot['selected_game_sha256']
            or multi['restored_bootstrap_sha256'] != setup_stage[setup_article]
            or multi_stage.get(multi_article) != multi['inputs_sha256'][multi_article]
            or setup_article not in multi_stage or multi_stage[setup_article] == setup_stage[setup_article] or entry not in multi_stage
            or any(multi_stage.get(path) != pin for path, pin in setup_stage.items() if path not in (entry, setup_article))):
        raise ValueError('multi-context setup selects different public bootstrap sources or packet game')
    sequence = evidence[SEQUENTIAL_APPLICATION]
    sequence_stage = sequence['staged_experiment_sha256']
    extension = ('proof/ideal-attestation/sequential_packet_driver.rs', 'proof/ideal-attestation/sequential_packet_application.rs')
    if (sequence['selected_game_sha256'] != multi['selected_game_sha256']
            or sequence['staged_query_driver_sha256'] != multi['staged_query_driver_sha256']
            or any(sequence_stage.get(path) != multi_stage[path] for path in (setup_article, multi_article))
            or sequence['restored_staged_proof_sha256'] != {setup_article: stage[setup_article], **reached['restored_staged_proof_sha256']}
            or any(sequence_stage.get(path) != sequence['inputs_sha256'][path] for path in extension)
            or entry not in sequence_stage
            or any(sequence_stage.get(path) != pin for path, pin in stage.items() if path not in (entry, setup_article))):
        raise ValueError('sequential application selects different setup, scheduler or transfer proof')
    typed = evidence[TYPED_SETUP_REPLY]
    if (typed['selected_game_sha256'] != sequence['selected_game_sha256']
            or typed['staged_query_driver_sha256'] != sequence['staged_query_driver_sha256']
            or typed['staged_adapter_sha256'] != typed['inputs_sha256']['proof/ideal-attestation/typed_setup_reply.rs']
            or typed['inputs_sha256'][multi_article] != sequence_stage[multi_article]
            or typed['inputs_sha256'][setup_article] != boot['inputs_sha256'][setup_article]):
        raise ValueError('typed packet replies use a different adapter, source setup or challenger')
    query = evidence[SEQUENTIAL_QUERY]
    calculator = evidence[SEQUENTIAL_CALCULATOR]
    query_stage = query['staged_experiment_sha256']
    cap_bytes = json.dumps(query['cap_vectors'], sort_keys=True, separators=(',', ':')).encode()
    if (query['selected_game_sha256'] != sequence['selected_game_sha256']
            or query['staged_query_driver_sha256'] != sequence['staged_query_driver_sha256']
            or any(query_stage.get(p) != pin for p,pin in sequence_stage.items() if p != entry) or entry not in query_stage
            or calculator['game_sha256'] != query['selected_game_sha256']
            or calculator['signed_field_order'] != query['signed_field_order']
            or calculator['cap_vector_digest'] != hashlib.sha256(cap_bytes).hexdigest()):
        raise ValueError('sequential query envelope uses different scheduler, proof or signed counts')
    population = evidence[SETUP_POPULATION]
    population_stage = population['staged_experiment_sha256']
    transport_articles = ('setup_population_coupling.rs', 'setup_population_application.rs', 'setup_population_complete.rs')
    if (population['selected_game_sha256'] != query['selected_game_sha256']
            or population['staged_query_driver_sha256'] != query['staged_query_driver_sha256']
            or population['signed_field_order'] != query['signed_field_order']
            or entry not in population_stage
            or any(population_stage.get(path) != pin for path,pin in query_stage.items() if path != entry)
            or any(population_stage.get('proof/ideal-attestation/'+name) !=
                   population['inputs_sha256']['proof/ideal-attestation/'+name] for name in transport_articles)):
        raise ValueError('setup population coupling selects different scheduler, resource domain or application proof')
    represented = evidence[REPRESENTED_SETUP]
    extension = ('represented_setup_rows.rs', 'represented_setup_application.rs', 'represented_setup_complete.rs')
    representation_stage = represented['staged_experiment_sha256']
    if (represented['staged_query_driver_sha256'] != population['staged_query_driver_sha256']
            or represented['selected_game_sha256'] != population['selected_game_sha256']
            or represented['signed_field_order'] != population['signed_field_order']
            or entry not in representation_stage
            or any(representation_stage.get(path) != pin for path, pin in population_stage.items() if path != entry)
            or any(representation_stage.get('proof/ideal-attestation/' + part) !=
                   represented['inputs_sha256']['proof/ideal-attestation/' + part] for part in extension)):
        raise ValueError('represented setup selects different signed or measured application sources')
    for path in ('proof/ideal-attestation/check_application_bound.py', 'proof/ideal-attestation/replay_application_bound.py'):
        if evidence[REPRESENTED_REPLAY]['inputs_sha256'][path] != evidence[APPLICATION_REPLAY]['inputs_sha256'][path]:
            raise ValueError('represented tables use a different finite evaluator')
    captured = evidence[RECORDED_ACQUISITION]
    replayed_capture = evidence[PUBLIC_ACQUISITION_REPLAY]
    fixture = 'proof/ideal-attestation/recorded_setup_export_samples.json'
    evaluator = 'proof/ideal-attestation/replay_application_bound.py'
    if (captured['selected_game_sha256'] != population['selected_game_sha256']
            or captured['staged_query_driver_sha256'] != population['staged_query_driver_sha256']
            or captured['public_fixture']['fixture_sha256'] != captured['inputs_sha256'][fixture]
            or replayed_capture['inputs_sha256'][fixture] != captured['inputs_sha256'][fixture]
            or replayed_capture['inputs_sha256'][evaluator] != evidence[APPLICATION_REPLAY]['inputs_sha256'][evaluator]):
        raise ValueError('recorded acquisition selects different public evidence, evaluator or challenger')
    mixture = evidence[POLICY_MIXTURE]
    mixed_capture = evidence[RECORDED_POLICY_MIXTURE]
    mixture_stage = mixture['staged_experiment_sha256']
    added = ('proof/ideal-attestation/policy_mixture.rs', 'proof/ideal-attestation/policy_mixture_application.rs')
    if (mixture['staged_query_driver_sha256'] != represented['staged_query_driver_sha256']
            or entry not in mixture_stage
            or any(mixture_stage.get(p) != pin for p, pin in representation_stage.items() if p != entry)
            or any(mixture_stage.get(p) != mixture['inputs_sha256'][p] for p in added)
            or mixed_capture['inputs_sha256']['proof/ideal-attestation/policy_mixture.py'] != mixture['inputs_sha256']['proof/ideal-attestation/policy_mixture.py']
            or mixed_capture['inputs_sha256'][fixture] != captured['inputs_sha256'][fixture]):
        raise ValueError('seed mixture selects a different conditional theorem, application evaluator or public capture')
    projection = evidence[PUBLIC_OBSERVER_PROJECTION]
    if (projection['captured_fixture'] != captured['public_fixture']
            or projection['staged_query_driver_sha256'] != captured['staged_query_driver_sha256']
            or projection['inputs_sha256'][fixture] != captured['inputs_sha256'][fixture]):
        raise ValueError('public observer projection selects different captured executions')
    initial = evidence[INITIAL_SEED_APPLICATION]
    stages = initial['restored_stages_sha256']
    scheduler_path = 'proof/ideal-attestation/sequential_packet_driver.rs'
    if (initial['selected_game_sha256'] != represented['selected_game_sha256']
            or initial['signed_field_order'] != represented['signed_field_order']
            or initial['staged_query_driver_sha256'] != captured['staged_query_driver_sha256']
            or initial['public_fixture'] != captured['public_fixture']
            or stages['represented_entry'] != representation_stage[entry]
            or stages['represented_query_driver_wrapper'] != representation_stage[scheduler_path]
            or stages['capture_entry'] != captured['staged_entry_sha256']
            or stages['capture_query_driver_wrapper'] != captured['staged_sequential_driver_sha256']):
        raise ValueError('initial-seed reconstruction selects a different acquisition or application stage')
    closed = evidence[CLOSED_PUBLIC_APPLICATION]
    closed_stage = closed['staged_experiment_sha256']
    previous = evidence[MEASURED_APPLICATION]['staged_experiment_sha256']
    history_article = 'proof/ideal-attestation/measured_history_overlap.rs'
    closed_inputs = evidence[CLOSED_PUBLIC_REPLAY]['inputs_sha256']
    if (entry not in closed_stage or any(closed_stage.get(path) != pin for path, pin in previous.items() if path != entry)
            or closed_stage.get(history_article) != evidence[MEASURED_OVERLAP]['staged_sources_sha256']['measured_history_overlap.rs']
            or any(closed_inputs[path] != evidence[APPLICATION_REPLAY]['inputs_sha256'][path] for path in
                   (evaluator, 'proof/ideal-attestation/measured_prefix_kernel.py'))):
        raise ValueError('closed public history bound selects different measured application laws')
    events = evidence[ATTEMPT_EVENT_FORMAT]
    comparison = evidence[ATTEMPT_EVENT_APPLICATION]['inputs_sha256']
    new_samples = 'proof/ideal-attestation/attempt_event_format_samples.json'
    codec = 'proof/ideal-attestation/attempt_event_format_codec.py'
    if (events['selected_game_sha256'] != captured['selected_game_sha256']
            or events['staged_query_driver_sha256'] != captured['staged_query_driver_sha256']
            or events['public_fixture']['fixture_sha256'] != events['inputs_sha256'][new_samples]
            or comparison[new_samples] != events['inputs_sha256'][new_samples] or comparison[codec] != events['inputs_sha256'][codec]
            or comparison[fixture] != captured['inputs_sha256'][fixture]
            or comparison[evaluator] != replayed_capture['inputs_sha256'][evaluator]):
        raise ValueError('per-attempt application replay selects different format, observations or evaluator')
    bridge = evidence[ATTEMPT_OBSERVER_BRIDGE]
    if (any(bridge['staged_query_driver_sha256'] != evidence[parent]['staged_query_driver_sha256']
            for parent in (ATTEMPT_EVENT_FORMAT, PUBLIC_OBSERVER_PROJECTION))
            or any(bridge['inputs_sha256'][path] != evidence[parent]['inputs_sha256'][path] for path, parent in
                   (('proof/ideal-attestation/check_attempt_event_format.py', ATTEMPT_EVENT_FORMAT),
                    ('proof/ideal-attestation/check_public_observer_projection.py', PUBLIC_OBSERVER_PROJECTION)))):
        raise ValueError('concrete observer bridge selects different format or projection stages')
    censored = evidence[CENSORED_APPLICATION]
    newer = censored['staged_experiment_sha256']
    older = evidence[CLOSED_PUBLIC_APPLICATION]['staged_experiment_sha256']
    added = ('proof/ideal-attestation/censored_application.rs', 'proof/ideal-attestation/censored_application_fixture.rs')
    if (entry not in newer or any(newer.get(path) != pin for path, pin in older.items() if path != entry)
            or any(newer.get(path) != censored['inputs_sha256'][path] for path in added)):
        raise ValueError('censored observations select different measured application sources')
    monitor = evidence[STOPPED_PUBLIC_OBSERVER]['inputs_sha256']
    environment = evidence[OBSERVER_ENVIRONMENT]['inputs_sha256']
    relay_proof = evidence[NATIVE_RELAY]
    images = relay_proof['native_image_sha256']
    if (images['client_sha256'] != client or service not in images['service_sha256'].values()
            or any(images[k] != evidence[PAIRED_PEERS][k] for k in ('model_sha256', 'client_sha256', 'service_sha256'))
            or any(monitor[path] != environment[path] for path in ('proof/ideal-attestation/joint_environment.rs',
                   'proof/ideal-attestation/joint_routing.rs', 'tee/boundary/src/finite_oracle.rs'))
            or any(monitor[path] != RECEIPTS[path] or relay_proof['input_sha256'][path] != RECEIPTS[path]
                   for path in (PAIRED_PEERS, PAIRED_MODEL))):
        raise ValueError('stopping observer selects different public runtime or native sessions')
    sampled = evidence[CENSORED_NATIVE_REPLAY]['inputs_sha256']
    observer = evidence[STOPPED_PUBLIC_OBSERVER]['inputs_sha256']
    native_loader = 'proof/ideal-attestation/native_relay_stopping.py'
    native_report = 'proof/noise-packets/native_relay_evidence.json'
    calculator_path = 'proof/noise-packets/application_risk_calculator.py'
    if (sampled[native_loader] != observer[native_loader] or sampled[native_report] != RECEIPTS[NATIVE_RELAY]
            or any(sampled[path] != RECEIPTS[path] for path in (PAIRED_PEERS, PAIRED_MODEL))
            or sampled[calculator_path] != evidence[APPLICATION_RISK]['inputs_sha256'][calculator_path]):
        raise ValueError('censored replay selects different archived traces, stopping monitor or calculator')
    observer_cost = evidence[STOP_OBSERVER_COST]['inputs_sha256']
    if (any(observer_cost[path] != evidence[STOPPED_PUBLIC_OBSERVER]['inputs_sha256'][path] for path in
            ('proof/ideal-attestation/stopped_public_observer.rs', 'proof/ideal-attestation/native_relay_stopping.py'))
            or any(observer_cost[path] != evidence[PACKET_RUNTIME]['inputs_sha256'][path] for path in
                   ('proof/noise-packets/packet_runtime_envelope.rs', 'proof/noise-packets/packet_runtime_envelope.py'))):
        raise ValueError('public stopping cost selects different observer code or signed runtime accounting')
    one_pass = evidence[INCREMENTAL_STOP]['inputs_sha256']
    shared = evidence[STOP_OBSERVER_COST]['inputs_sha256']
    if any(one_pass[path] != shared[path] for path in
           ('proof/ideal-attestation/stop_observer_cost.rs', 'proof/ideal-attestation/stopped_public_observer.rs',
            'proof/noise-packets/packet_runtime_envelope.rs')):
        raise ValueError('one-pass observer selects a different stopping rule or cost model')
    whole_run = evidence[INCREMENTAL_OBSERVER_BUDGET]['inputs_sha256']
    monitor = 'proof/ideal-attestation/incremental_stop.rs'
    calculator_path = 'proof/noise-packets/sequential_packet_calculator.py'
    if (whole_run[monitor] != one_pass[monitor]
            or whole_run[calculator_path] != calculator['inputs_sha256'][calculator_path]):
        raise ValueError('whole-run observer budget selects a different monitor or sequential packet game')
    replay = evidence[APPLICATION_REPLAY]
    overlap = evidence[MEASURED_OVERLAP]
    end_to_end = evidence[APPLICATION_RISK]
    prefix_modules = ('proof/ideal-attestation/device_prefix.rs', 'proof/ideal-attestation/measured_application_endpoints.rs',
                      'tee/boundary/src/finite_oracle.rs')
    if (replay['game_sha256'] != population['selected_game_sha256']
            or end_to_end['theorem_sha256'] != RECEIPTS[SETUP_POPULATION]
            or end_to_end['calculator_sha256'] != RECEIPTS[SEQUENTIAL_CALCULATOR]
            or any(overlap['staged_sources_sha256'].get(Path(path).name) != population_stage[path] for path in prefix_modules)
            or any(replay['inputs_sha256'].get(path) != pin for path, pin in end_to_end['inputs_sha256'].items())):
        raise ValueError('finite application replay selects a different measured prefix, packet game or evaluator')
    issuer = evidence[ISSUER_ORIGIN]
    archived = evidence[APPROVAL_GAME]
    cv = issuer['cryptoverif']
    monitor = cv['joint_alarm']
    original = archived['verified']['game']
    if (cv['tool_sha256'] != original['cryptoverif_sha256']
            or cv['default_cvl_sha256'] != original['standard_library_sha256']
            or any(monitor[k] != original['joint_loss_model'][k] for k in ('bound', 'time_definitions'))
            or issuer['inputs_sha256']['proof/ideal-attestation/check_public_context_bootstrap.py'] !=
            boot['inputs_sha256']['proof/ideal-attestation/check_public_context_bootstrap.py']
            or issuer['inputs_sha256']['proof/binding-monitor/monitor.cv'] !=
            archived['repository_inputs']['proof/binding-monitor/monitor.cv']):
        raise ValueError('issuer origin uses a different bootstrap or signature monitor')
    exposure = evidence[CLIENT_EXPOSURE]
    reader = evidence[LINUX_CLIENT_ENTROPY]
    sampling = evidence[LINUX_CLIENT_SAMPLING]
    if (client != exposure['trusted_client_elf_sha256'] or client != reader['elf_sha256']
            or any(sampling['native_provider'][key] != reader[key] for key in
                   ('source','elf_sha256','solver_sha256','native_loop_queries_unsat','symbolic_consumer_paths',
                    'symbolic_chunk_updates','retry_states'))
            or sampling['verus_sha256'] != exposure['tools_sha256']['verus']):
        raise ValueError('trusted challenge exposure selects a different client or sampling proof')
    independent = evidence[INDEPENDENT_KEY]
    if independent['parents_sha256'] != {key: RECEIPTS[key] for key in (CONSTRUCTOR, NATIVE_PAIR_COUNT, PACKET_CONTEXT)}:
        raise ValueError('independent key estimate selects different evidence')
    native = independent['pinned_native_and_sampling']
    count = evidence[NATIVE_PAIR_COUNT]['checked_statement_sha256']['DALEK_TWO_DRAW_BYTE_COLLISION_PROBABILITY']
    if (native['original_service_elf_sha256'] != evidence[CONSTRUCTOR]['elf_sha256']
            or native['independent_pair_statement_sha256'] != count
            or native['fixed_target_max_numerator'] != 2
            or native['fixed_target_uniform_clamped_denominator'] != str(2**251)):
        raise ValueError('independent key estimate selects a different native service or counting theorem')
    return {
        'typed_setup_replies': {
            'receipt_sha256': RECEIPTS[TYPED_SETUP_REPLY], 'sequential_application_sha256': RECEIPTS[SEQUENTIAL_APPLICATION],
            'public_atom_encoding_verified': False,
            'scope': 'The adapter recovers both actual Ready frames from one public reply and preserves their ordered typed history on the sealed challenger. Public atom representations, efficient challenger realization and Nitro authorization remain release-specific.'},
        'setup_population_coupling': {
            'receipt_sha256': RECEIPTS[SETUP_POPULATION], 'query_budget_sha256': RECEIPTS[SEQUENTIAL_QUERY],
            'finite_evaluator_sha256': RECEIPTS[APPLICATION_REPLAY], 'measured_history_overlap_sha256': RECEIPTS[MEASURED_OVERLAP],
            'application_risk_sha256': RECEIPTS[APPLICATION_RISK],
            'represented_setup_sha256': RECEIPTS[REPRESENTED_SETUP], 'represented_tables_sha256': RECEIPTS[REPRESENTED_REPLAY],
            'public_acquisition_sha256': RECEIPTS[RECORDED_ACQUISITION], 'public_acquisition_replay_sha256': RECEIPTS[PUBLIC_ACQUISITION_REPLAY],
            'policy_mixture_sha256': RECEIPTS[POLICY_MIXTURE], 'recorded_policy_mixture_sha256': RECEIPTS[RECORDED_POLICY_MIXTURE],
            'one_pass_stop_sha256': RECEIPTS[INCREMENTAL_STOP],
            'one_pass_sequential_budget_sha256': RECEIPTS[INCREMENTAL_OBSERVER_BUDGET],
            'stop_observer_cost_sha256': RECEIPTS[STOP_OBSERVER_COST],
            'censored_native_replay_sha256': RECEIPTS[CENSORED_NATIVE_REPLAY],
            'stopped_public_observer_sha256': RECEIPTS[STOPPED_PUBLIC_OBSERVER],
            'censored_application_sha256': RECEIPTS[CENSORED_APPLICATION],
            'attempt_observer_bridge_sha256': RECEIPTS[ATTEMPT_OBSERVER_BRIDGE],
            'attempt_event_format_sha256': RECEIPTS[ATTEMPT_EVENT_FORMAT],
            'attempt_event_application_sha256': RECEIPTS[ATTEMPT_EVENT_APPLICATION],
            'closed_public_application_sha256': RECEIPTS[CLOSED_PUBLIC_APPLICATION],
            'closed_public_replay_sha256': RECEIPTS[CLOSED_PUBLIC_REPLAY],
            'initial_seed_application_sha256': RECEIPTS[INITIAL_SEED_APPLICATION],
            'public_observer_projection_sha256': RECEIPTS[PUBLIC_OBSERVER_PROJECTION],
            'deployment_transition_laws_verified': False,
            'scope': 'Finite local transition couplings bound disagreement between acquired and measured setup on each arm. The full application theorem pays for the first public discrepancy and residual disagreement on surviving handoffs. The chosen deployment supplies its conditional transition laws.'},
        'sequential_query_budget': {
            'receipt_sha256': RECEIPTS[SEQUENTIAL_QUERY], 'calculator_sha256': RECEIPTS[SEQUENTIAL_CALCULATOR],
            'sequential_application_sha256': RECEIPTS[SEQUENTIAL_APPLICATION], 'runtime_sha256': RECEIPTS[PACKET_RUNTIME],
            'signed_field_order': query['signed_field_order'], 'deployment_program_cost_verified': False,
            'scope': 'The complete application theorem covers the full setup and suffix log with a finite scheduler witness. Signed traffic channels use the suffix horizon. The actual program, cost inputs and deployment laws require evidence.'},
        'sequential_application': {
            'receipt_sha256': RECEIPTS[SEQUENTIAL_APPLICATION], 'multi_context_setup_sha256': RECEIPTS[MULTI_SETUP],
            'reached_application_sha256': RECEIPTS[REACHED_APPLICATION], 'joint_deployment_laws_verified': False,
            'scope': 'Both arms run the same bounded adaptive public setup policy and observation code. Each arm continues from its own reached joint state. Deployment requires both laws, an efficient challenger and issuer, cryptographic bounds and the public and private loss budgets.'},
        'issuer_query_refinement': {
            'proof_sha256': RECEIPTS[ISSUANCE_REFINEMENT], 'game_sha256': issuance['selected_game_sha256'],
            'query_computable_before_issuer_feedback': True, 'deployment_issuance_law_verified': False,
            'complete_public_issuer_log': {'proof_sha256': RECEIPTS[ISSUANCE_COUPLING],
                'stopped_handoff_sha256': RECEIPTS[STOPPED_ISSUER_HANDOFF],
                'packet_application_sha256': RECEIPTS[ISSUER_PACKET_APPLICATION],
                'resource_frontier_sha256': RECEIPTS[PACKET_RESOURCE_FRONTIER],
                'blind_integrity_sha256': RECEIPTS[PACKET_BLIND_INTEGRITY],
                'blind_work_sha256': RECEIPTS[PACKET_BLIND_WORK],
                'exposed_integrity_sha256': RECEIPTS[PACKET_EXPOSED_INTEGRITY],
                'uniform_size_guard_sha256': RECEIPTS[PACKET_UNIFORM_SIZE_GUARD],
                'exposed_tester_work_sha256': RECEIPTS[PACKET_EXPOSED_TESTER_WORK],
                'primitive_certificates_sha256': RECEIPTS[PACKET_PRIMITIVE_CERTIFICATES],
                'empty_handshake_privacy_sha256': RECEIPTS[EMPTY_HANDSHAKE_PRIVACY],
                'traffic_privacy_sha256': RECEIPTS[TRAFFIC_PRIVACY],
                'hkdf_prf_sha256': RECEIPTS[HKDF_PRF],
                'hash_collision_sha256': RECEIPTS[HASH_COLLISION],
                'odh_extract_sha256': RECEIPTS[PACKET_ODH_EXTRACT],
                'stopped_entropy_application_sha256': RECEIPTS[STOPPED_ENTROPY_APPLICATION],
                'joint_workload_refinement_sha256': RECEIPTS[JOINT_WORKLOAD_REFINEMENT],
                'release_workload_estimate_sha256': RECEIPTS[RELEASE_WORKLOAD_ESTIMATE],
                'exact_finite_variation': True, 'charges': ['stop_or_next_claim', 'reached_issuer_return'],
                'public_sampler': {'proof_sha256': RECEIPTS[CAUSAL_ISSUER_SAMPLER], 'tickets_per_query': 256,
                                   'requires_calibrated_source_law': True, 'fresh_challenge_bits': 256}}},
        'multi_context_setup': {
            'receipt_sha256': RECEIPTS[MULTI_SETUP], 'public_setup_sha256': RECEIPTS[PUBLIC_BOOTSTRAP],
            'retained_scheduler_sha256': RECEIPTS[RETAINED_DRIVER], 'deployment_setup_verified': False,
            'scope': 'The bounded public policy starts the challenger once and may request further contexts on the same scheduler. Every completion or refusal contributes its actual forwarded calls. A terminal setup ends the sequence.'},
        'reached_application': {
            'receipt_sha256': RECEIPTS[REACHED_APPLICATION], 'public_setup_sha256': RECEIPTS[PUBLIC_BOOTSTRAP],
            'retained_scheduler_sha256': RECEIPTS[RETAINED_DRIVER], 'joint_deployment_laws_verified': False,
            'scope': 'Both complete packet arms run the selected bootstrap and continue with their own reached scheduler and protected state. Qualification requires the two full joint endpoint laws, an efficient computational realization, the device and application costs and the signed packet bounds.'},
        'trusted_challenge_exposure': {
            'receipt_sha256': RECEIPTS[CLIENT_EXPOSURE], 'issuer_origin_sha256': RECEIPTS[ISSUER_ORIGIN],
            'client_elf_sha256': client, 'deployment_entropy_verified': False,
            'scope': 'Only linked fresh client draws are priced against distinct challenges registered before each draw. Caller challenges, unlinked samples and later registrations retain their own discrepancy allowances.'},
        'client_approval_origin': {
            'receipt_sha256': RECEIPTS[ISSUER_ORIGIN], 'public_setup_sha256': RECEIPTS[PUBLIC_BOOTSTRAP],
            'signature_monitor_sha256': RECEIPTS[APPROVAL_GAME], 'joint_alarm_bound': monitor['bound'],
            'deployment_issuance_verified': False,
            'scope': 'The client checks the received offer independently. Approval of a different tuple requires a prior owner for that challenge or a concrete exception in issuer coverage, key use, signatures or binding hashes.'},
        'public_setup': {
            'receipt_sha256': RECEIPTS[PUBLIC_BOOTSTRAP], 'context_origin_sha256': RECEIPTS[PACKET_CONTEXT],
            'packet_reduction_sha256': RECEIPTS[MIDDLE_PACKET], 'live_issuer_verified': False,
            'scope': 'The caller submits the exact offer and binding for the challenge and the public key returned in that context. Issuance requires a permit for the claim. Additional contexts share the same started port.'},
        'retained_scheduler': {
            'receipt_sha256': RECEIPTS[RETAINED_DRIVER], 'full_prefix_sha256': RECEIPTS[GLOBAL_PACKET],
            'staged_query_driver_sha256': retained['staged_query_driver_sha256'],
            'scope': 'The suffix receives the earlier scheduler, queue and sealed port. Its emitted calls extend the original trace, including silent replies, consumed lanes and prior enrollment.'},
        'independent_key_match': {
            'receipt_sha256': RECEIPTS[INDEPENDENT_KEY], 'native_reference_sha256': native['original_service_elf_sha256'],
            'native_reference_is_selected_service': native['original_service_elf_sha256'] == service,
            'per_draw_upper': f"2/{2**251}", 'deployment_entropy_verified': False},
        'context_origin_sha256': RECEIPTS[PACKET_CONTEXT],
        'game_sha256': context['erased_game_sha256'],
        'scope': 'The announced public key, prologue, challenge and offer belong to the same packet context on the reached role paths. The responder uses the corresponding scalar. Verifying the offer issuer requires separate evidence.'}


def selected_conditional_evidence(name, paired, evidence):
    parents = {COMMITTED_HEADER: (HEADER_DEADLINE,), HEADER_GROUPS: (HEADER_ROUND,),
               HEADER_OVERLAP: (HEADER_GROUPS, COMMITTED_HEADER),
               ROBUST_HEADER: (HEADER_GROUPS, HEADER_OVERLAP),
               JOINT_BUDGET: (ROBUST_HEADER, CALLBACK_PRIVATE_LOSS),
               PACKET_RUNTIME: (PACKET_RISK,),
               HASH_CARRIER: (EXPONENT_LAW,),
               EXPONENT_LAW: (PACKET_RISK,),
               RETAINED_DRIVER: (GLOBAL_PACKET,),
               CLIENT_EXPOSURE: (LINUX_CLIENT_ENTROPY, LINUX_CLIENT_SAMPLING, ISSUER_ORIGIN),
               TYPED_SETUP_REPLY: (SEQUENTIAL_APPLICATION,),
               SETUP_POPULATION: (SEQUENTIAL_QUERY,),
               MEASURED_OVERLAP: (MEASURED_APPLICATION,),
               REPRESENTED_SETUP: (SETUP_POPULATION,),
               REPRESENTED_REPLAY: (APPLICATION_REPLAY, REPRESENTED_SETUP),
               RECORDED_ACQUISITION: (SETUP_POPULATION,),
               PUBLIC_ACQUISITION_REPLAY: (RECORDED_ACQUISITION, REPRESENTED_REPLAY),
               POLICY_MIXTURE: (REPRESENTED_SETUP, APPLICATION_REPLAY),
               RECORDED_POLICY_MIXTURE: (POLICY_MIXTURE, PUBLIC_ACQUISITION_REPLAY),
               INCREMENTAL_STOP: (STOP_OBSERVER_COST,),
               INCREMENTAL_OBSERVER_BUDGET: (INCREMENTAL_STOP, SEQUENTIAL_CALCULATOR,),
               STOP_OBSERVER_COST: (STOPPED_PUBLIC_OBSERVER, PACKET_RUNTIME,),
               CENSORED_NATIVE_REPLAY: (CENSORED_APPLICATION, STOPPED_PUBLIC_OBSERVER,),
               STOPPED_PUBLIC_OBSERVER: (OBSERVER_ENVIRONMENT, NATIVE_RELAY,),
               CENSORED_APPLICATION: (CLOSED_PUBLIC_APPLICATION,),
               ATTEMPT_OBSERVER_BRIDGE: (ATTEMPT_EVENT_FORMAT, PUBLIC_OBSERVER_PROJECTION,),
               ATTEMPT_EVENT_FORMAT: (RECORDED_ACQUISITION,),
               ATTEMPT_EVENT_APPLICATION: (ATTEMPT_EVENT_FORMAT, PUBLIC_ACQUISITION_REPLAY,),
               CLOSED_PUBLIC_APPLICATION: (MEASURED_OVERLAP, MEASURED_APPLICATION,),
               CLOSED_PUBLIC_REPLAY: (CLOSED_PUBLIC_APPLICATION, APPLICATION_REPLAY,),
               INITIAL_SEED_APPLICATION: (REPRESENTED_SETUP, RECORDED_ACQUISITION,),
               PUBLIC_OBSERVER_PROJECTION: (RECORDED_ACQUISITION, MEASURED_APPLICATION,),
               APPLICATION_REPLAY: (SETUP_POPULATION, SEQUENTIAL_CALCULATOR, APPLICATION_RISK, MEASURED_OVERLAP),
               SEQUENTIAL_QUERY: (SEQUENTIAL_APPLICATION,),
               SEQUENTIAL_CALCULATOR: (SEQUENTIAL_QUERY, PACKET_RUNTIME, HASH_CARRIER),
               SEQUENTIAL_APPLICATION: (REACHED_APPLICATION, MULTI_SETUP),
               MULTI_SETUP: (PUBLIC_BOOTSTRAP, RETAINED_DRIVER),
               PUBLIC_BOOTSTRAP: (MIDDLE_PACKET,),
               REACHED_APPLICATION: (PUBLIC_BOOTSTRAP, RETAINED_DRIVER),
               ISSUANCE_REFINEMENT: (MULTI_SETUP,), ISSUANCE_COUPLING: (ISSUANCE_REFINEMENT, HEADER_OVERLAP),
               CAUSAL_ISSUER_SAMPLER: (ISSUANCE_COUPLING, NSM_REQUEST, NSM_RESPONSE, CLIENT_EXPOSURE),
               ISSUER_ORIGIN: (PUBLIC_BOOTSTRAP,),
               GLOBAL_PACKET: (MEASURED_APPLICATION, MIDDLE_PACKET),
               CONDITIONED_PACKET: (MEASURED_APPLICATION, MIDDLE_PACKET),
               MIDDLE_PACKET: (PACKET_ENVIRONMENT, PACKET_MATH, PACKET_RISK, JOINT_BUDGET),
               MEASURED_APPLICATION: (MEASURED_CONTINUATION, JOINT_BUDGET),
               PACKET_MATH: (JOINT_BUDGET,), PACKET_RISK: (PACKET_MATH, LENGTH_DUMMY),
               HEADER_ROUND: (HEADER_DEADLINE, CAUSAL_ROUND),
               HEADER_DEADLINE: (PUBLIC_HEADER,), CAUSAL_ROUND: (TRIAL_SAMPLING,),
               ENROLLED_CALLBACK: (RECORDED_PRODUCER,), ADDRESSED_CALLBACK: (ENROLLED_CALLBACK, POLL_OBSERVATIONS),
               CALLBACK_PRIVATE_LOSS: (ADDRESSED_CALLBACK, CAUSAL_ROUND),
               RECORDED_PRODUCER: (MODEL_ANSWER, PRODUCER_STATUS, POLL_BUDGET)}
    for child, dependencies in parents.items():
        if evidence[child]['parents_sha256'] != {path: RECEIPTS[path] for path in dependencies}:
            raise ValueError(f'conditional proof selects different prerequisite receipts: {child}')

    def source(path, receipt):
        return evidence[receipt]['inputs_sha256'][path]

    def common_sources(paths, receipts):
        for path in paths:
            if len({source(path, proof) for proof in receipts}) != 1:
                raise ValueError(f'conditional proofs disagree on source: {path}')

    base_header = ('proof/ideal-attestation/public_response_header.rs', 'proof/noise-packets/application_frame.rs',
                   'tee/boundary/src/finite_oracle.rs', 'tee/boundary/src/offer.rs')
    common_sources(base_header, (PUBLIC_HEADER, HEADER_DEADLINE, COMMITTED_HEADER, HEADER_ROUND))
    common_sources(('proof/ideal-attestation/header_deadline_mass.rs', 'proof/ideal-attestation/header_deadline_profile.rs'),
                   (HEADER_DEADLINE, COMMITTED_HEADER, HEADER_ROUND))
    common_sources(('proof/ideal-attestation/causal_round_loss.rs',), (CAUSAL_ROUND, HEADER_ROUND))
    common_sources(('proof/ideal-attestation/header_round_loss.rs',), (HEADER_ROUND, HEADER_GROUPS))
    common_sources(('tee/boundary/src/finite_oracle.rs',), (HEADER_ROUND, HEADER_OVERLAP))
    common_sources(('proof/ideal-attestation/header_overlap.rs',), (ROBUST_HEADER, HEADER_OVERLAP))
    common_sources(('proof/ideal-attestation/header_public_groups.rs',), (ROBUST_HEADER, HEADER_GROUPS))
    common_sources(('proof/ideal-attestation/header_robust_calibration.rs',), (JOINT_BUDGET, ROBUST_HEADER))
    common_sources(('proof/ideal-attestation/callback_private_loss.rs',), (JOINT_BUDGET, CALLBACK_PRIVATE_LOSS))
    common_sources(('proof/ideal-attestation/packet_advantage_arithmetic.rs',), (PACKET_RISK, PACKET_MATH))
    common_sources(('proof/ideal-attestation/continuation.rs', 'proof/ideal-attestation/coupling.rs'),
                   (MEASURED_APPLICATION, MEASURED_CONTINUATION))
    joint_article = 'proof/ideal-attestation/joint_header_callback_bound.rs'
    if evidence[MEASURED_APPLICATION]['staged_experiment_sha256'][joint_article] != source(joint_article, JOINT_BUDGET):
        raise ValueError('measured prefix uses a different application theorem')
    common_sources(('proof/ideal-attestation/packet_environment.rs',), (MIDDLE_PACKET, PACKET_ENVIRONMENT))
    driver = evidence[MIDDLE_PACKET]
    expression = 'proof/ideal-attestation/checked_packet_expression.rs'
    if (driver['selected_game_sha256'] != evidence[PACKET_ENVIRONMENT]['generated_game_sha256']
            or driver['selected_game_sha256'] != evidence[PACKET_RISK]['packet']['game_sha256']
            or driver['outer_variables'] != evidence[PACKET_RISK]['outer_variables']
            or driver['staged_experiment_sha256'][expression] != evidence[PACKET_RISK]['generated_statement_sha256']):
        raise ValueError('packet reduction selects a different game, resource order or arithmetic theorem')

    def check_measured_packet_modules(stage):
        # Both parent crates append their module declarations to this entry point.
        # Their other compiled modules are copied verbatim into the combined proof.
        entry = 'proof/ideal-attestation/header_public_groups.rs'
        for parent in (MEASURED_APPLICATION, MIDDLE_PACKET):
            modules = evidence[parent]['staged_experiment_sha256']
            if entry not in stage or any(stage.get(p) != pin for p, pin in modules.items() if p != entry):
                raise ValueError('measured packet proof uses different compiled predecessor modules')

    check_measured_packet_modules(evidence[GLOBAL_PACKET]['staged_experiment_sha256'])
    check_measured_packet_modules(evidence[CONDITIONED_PACKET]['staged_join_sha256'])
    packet = evidence[LENGTH_DUMMY]['packet']
    risk = evidence[PACKET_RISK]['packet']
    if (risk['game_sha256'] != packet['game_sha256'] or risk['queries'] != packet['queries_proved']
            or risk['time_aliases'] != len(packet['time_aliases'])
            or risk['expression_sha256'] != hashlib.sha256(packet['bit_secrecy'].encode()).hexdigest()):
        raise ValueError('selected packet bound differs from the checked CryptoVerif game')
    timing = evidence[PACKET_RUNTIME]
    alias_bytes = json.dumps(packet['time_aliases'], sort_keys=True, separators=(',', ':')).encode()
    if (timing['game_sha256'] != risk['game_sha256'] or timing['alias_count'] != len(packet['time_aliases'])
            or timing['time_aliases_sha256'] != hashlib.sha256(alias_bytes).hexdigest()):
        raise ValueError('runtime envelope uses different signed aliases or packet game')
    carrier = evidence[HASH_CARRIER]
    common_sources(('proof/ideal-attestation/packet_advantage_arithmetic.rs',), (HASH_CARRIER, PACKET_MATH))
    common_sources(('proof/noise-packets/packet_advantage_inputs.py',), (HASH_CARRIER, EXPONENT_LAW))
    if (carrier['game_sha256'] != risk['game_sha256'] or carrier['output_bytes'] != 32
            or carrier['carrier_cardinality'] != 2**256 or carrier['signed_term'] !=
            {'coefficient': 2, 'count': '#c_config_initiator', 'power': 1, 'leaf': '1/|hashoutput_t|'}):
        raise ValueError('different packet hash carrier or reciprocal term')
    exponent = evidence[EXPONENT_LAW]
    collision_names = ('Pcoll1rand', 'Pcoll2rand')
    if (exponent['game_sha256'] != risk['game_sha256'] or exponent['library_sha256'] != packet['library_sha256']
            or exponent['exact_collision_calls'] != [n+'(Z_t)' for n in collision_names]
            or exponent['conditional_upper'] != {n: f'1/{2**251}' for n in collision_names}):
        raise ValueError('exponent collision law uses a different game, type or fraction')
    common_sources(('proof/ideal-attestation/causal_round_loss.rs', 'proof/ideal-attestation/joint_environment.rs'),
                   (CALLBACK_PRIVATE_LOSS, CAUSAL_ROUND))
    common_sources(('proof/ideal-attestation/check_addressed_callback.py',), (CALLBACK_PRIVATE_LOSS, ADDRESSED_CALLBACK))
    common_sources(CALLBACK_SOURCES, (RECORDED_PRODUCER, APPLICATION))
    common_sources(('tee/producer/src/lib.rs', 'src/text.rs', 'src/generation.rs', 'src/generation_verified.rs'),
                   (POLL_BUDGET, PRODUCER_STATUS, RECORDED_PRODUCER))
    common_sources(('tee/producer/src/lib.rs', 'tee/boundary/src/composition.rs', 'src/text.rs'),
                   (MODEL_ANSWER, RECORDED_PRODUCER))
    common_sources(('proof/ideal-attestation/producer_status_generation.rs',), (ENROLLED_CALLBACK, PRODUCER_STATUS))
    common_sources(('proof/model-decoder/generation_poll_budget.rs',), (ENROLLED_CALLBACK, POLL_BUDGET))
    common_sources(('proof/ideal-attestation/enrolled_callback_port.rs', 'proof/ideal-attestation/enrolled_callback.rs'),
                   (ADDRESSED_CALLBACK, ENROLLED_CALLBACK))
    common_sources(('proof/noise-packets/poll_observations.rs', 'proof/noise-packets/poll_observations_wire.rs'),
                   (ADDRESSED_CALLBACK, POLL_OBSERVATIONS))
    recorded, enrolled = evidence[RECORDED_PRODUCER], evidence[ENROLLED_CALLBACK]
    guard = 'enrolled_callback_port.rs'
    if enrolled['staged_producer'][guard] != source('proof/ideal-attestation/' + guard, ENROLLED_CALLBACK):
        raise ValueError('enrolled callback guard differs from its staged source')
    if any(enrolled[k] != recorded[k] for k in ('staged_boundary', 'staged_scheduler')):
        raise ValueError('enrolled callback selects different staged boundary or scheduler')

    checkpoint = paired['weights_sha256']
    polls = evidence[POLL_OBSERVATIONS]
    addressed = evidence[ADDRESSED_CALLBACK]
    if (addressed['erased']['checkpoint_sha256'] != checkpoint or polls['public_checkpoint_sha256'] != checkpoint
            or polls['selected_service_sha256'] != paired['paired_images']['framed']):
        raise ValueError('addressed callback observations select a different checkpoint or framed reference service')
    if any(addressed[k] != enrolled[k] for k in ('staged_boundary', 'staged_scheduler')):
        raise ValueError('addressed callback selects different staged boundary or scheduler')
    if (any(evidence[proof]['erased']['checkpoint_sha256'] != checkpoint
            for proof in (ENROLLED_CALLBACK, RECORDED_PRODUCER, PRODUCER_STATUS))
            or evidence[MODEL_ANSWER]['erased']['selected_sha256'] != checkpoint):
        raise ValueError('enrolled callback selects a different checkpoint')

    replay = evidence[COMMITTED_HEADER]['public_wire_replay']
    roles = {'original': 'calibration', 'framed': 'held_out'}
    if (replay['calibration_service'] != 'original' or replay['held_out_service'] != 'framed'
            or set(replay['public_transfer_projection']) != set(roles)):
        raise ValueError('committed header changes calibration or held-out service roles')
    archives = ((PAIRED_PEERS, 'honest', paired['protocol_replay_sha256']),
                (PAIRED_MODEL, 'model-answer', paired['inference_replay_sha256']))
    for proof, _, digest in archives:
        report = evidence[proof]
        if (source(proof, COMMITTED_HEADER) != digest or digest != RECEIPTS[proof]
                or report['service_sha256'] != paired['paired_images']
                or report['service_sha256'][name] != paired['service_elf_sha256']
                or report['client_sha256'] != paired['client_elf_sha256'] or report['model_sha256'] != checkpoint):
            raise ValueError('committed header selects different paired receipt, service, client or model')
    for profile in roles:
        observed = [archived_header(evidence[proof], schedule, profile) for proof, schedule, _ in archives]
        if gate.canonical(observed) != gate.canonical(replay['public_transfer_projection'][profile]):
            raise ValueError('committed header differs from the addressed native relay projection')

    # The replay used a single fixed zero-prefix commitment on both held-out
    # runs. Check its published counts against exactly the accepted relay bytes.
    commitment = '0000001a'
    held_out = replay['public_transfer_projection']['framed']
    first = sum(header[:2 * cuts[0]] == commitment[:2 * cuts[0]] for header, cuts in held_out)
    complete = sum(header == commitment for header, _ in held_out)
    runs = len(held_out)
    summary = ['zero-byte-prefix commitments ' + ' '.join([commitment] * runs),
               f'matched {first}/{runs} first relay header pieces and {complete}/{runs} completed headers']
    if replay['verified_output'] != summary:
        raise ValueError('committed header result disagrees with its held-out relay bytes')
    coverage = header_calibration.archive_bounds(replay['public_transfer_projection'])
    if gate.canonical(coverage) != gate.canonical(evidence[HEADER_OVERLAP]['two_schedule_coverage']):
        raise ValueError('partial header coverage differs from the archived public chunks')
    return {
        'service_profile': name, 'service_elf_sha256': paired['service_elf_sha256'],
        'client_elf_sha256': paired['client_elf_sha256'], 'checkpoint_sha256': checkpoint,
        'committed_header': {
            'receipt_sha256': RECEIPTS[COMMITTED_HEADER], 'role': roles[name],
            'calibration_service_elf_sha256': paired['paired_images']['original'],
            'held_out_service_elf_sha256': paired['paired_images']['framed'],
            'archives': {schedule: {'receipt_sha256': digest, 'header_hex': projection[0],
                                    'relay_header_write_sizes': projection[1]}
                         for (_, schedule, digest), projection in zip(archives, replay['public_transfer_projection'][name])},
            'held_out_result': {'commitment_hex': commitment, 'runs': runs,
                                'matching_first_transfers': first, 'matching_complete_headers': complete},
            'scope': 'Two local QEMU public response-header projections under the archived relay schedules.'},
        'enrolled_callback': {
            'receipt_sha256': RECEIPTS[ENROLLED_CALLBACK], 'recorded_producer_sha256': RECEIPTS[RECORDED_PRODUCER],
            'ordinary_source_sha256': {path: source(path, RECORDED_PRODUCER) for path in CALLBACK_SOURCES},
            'staged_guard_entry': 'enrolled_callback_port::guarded_record',
            'staged_guard_source_sha256': enrolled['staged_producer'][guard],
            'guard_deployment_verified': False,
            'scope': 'Staged source proof for callbacks enrolled in the common causal policy and for checking exhaustion before encoding. Deployment of the guard requires separate evidence.'},
        'conditional_round_budget': {
            'receipt_sha256': RECEIPTS[HEADER_ROUND], 'deadline_receipt_sha256': RECEIPTS[HEADER_DEADLINE],
            'causal_round_receipt_sha256': RECEIPTS[CAUSAL_ROUND],
            'scope': 'Finite fair-block theorem conditional on per-prefix profile alignment, common feedback and residual costs. A numerical release probability requires deployment-specific inputs.'},
        'addressed_callback': {
            'receipt_sha256': RECEIPTS[ADDRESSED_CALLBACK], 'enrolled_callback_sha256': RECEIPTS[ENROLLED_CALLBACK],
            'public_observations_sha256': RECEIPTS[POLL_OBSERVATIONS],
            'poll_replay_service_elf_sha256': polls['selected_service_sha256'],
            'poll_replay_uses_selected_service': polls['selected_service_sha256'] == paired['service_elf_sha256'],
            'deployment_schedule_verified': False,
            'scope': 'Staged model with one-use addressed observations. Sequential readers share one enrollment and checkpoint. General concurrent timing and worker registration require deployment evidence.'},
        'private_callback_budget': {
            'receipt_sha256': RECEIPTS[CALLBACK_PRIVATE_LOSS], 'addressed_callback_sha256': RECEIPTS[ADDRESSED_CALLBACK],
            'causal_round_receipt_sha256': RECEIPTS[CAUSAL_ROUND],
            'scope': 'Counts first private differences only on public-equal histories. With matching surrounding traffic and aligned jointly qualified calls on equal decoded weights, one-sided withholding bounds the private cost. Deployment event probabilities require separate evidence.'},
        'public_group_budget': {
            'receipt_sha256': RECEIPTS[HEADER_GROUPS], 'round_receipt_sha256': RECEIPTS[HEADER_ROUND],
            'deployment_law_verified': False,
            'scope': 'One header offer per public history, signal and command. Its score uses the conditional histogram of accepted chunks. Actual deployment weights and residual costs require separate evidence.'},
        'partial_header_coverage': {
            'receipt_sha256': RECEIPTS[HEADER_OVERLAP], 'two_schedule_coverage': coverage,
            'scope': 'The reference and comparison each assign one ticket to each of the two archived schedules. Deployment probabilities require separate evidence.'},
        'robust_header_budget': {
            'receipt_sha256': RECEIPTS[ROBUST_HEADER], 'coverage_receipt_sha256': RECEIPTS[HEADER_OVERLAP],
            'two_schedule_miss_bounds': archived_header_caps(replay['public_transfer_projection'], coverage, commitment),
            'scope': 'Upper counts for the public commitment on the two equally weighted archived schedules. Other public differences and deployment schedules require their own evidence.'},
        'joint_application_budget': {
            'receipt_sha256': RECEIPTS[JOINT_BUDGET], 'public_header_sha256': RECEIPTS[ROBUST_HEADER],
            'private_callback_sha256': RECEIPTS[CALLBACK_PRIVATE_LOSS], 'deployment_bound_verified': False,
            'scope': 'Both finite arms use their own combined public and private first-difference costs. The shared game term enters once. A numerical bound for this release requires its execution laws and game bound.'},
        'measured_application_budget': {
            'receipt_sha256': RECEIPTS[MEASURED_APPLICATION], 'continuation_sha256': RECEIPTS[MEASURED_CONTINUATION],
            'joint_application_sha256': RECEIPTS[JOINT_BUDGET], 'device_law_verified': False,
            'scope': 'One observer sees the full public device history and addressed application replies. The first mismatch in the device state or public prefix is charged once. The common handoff law can correlate public history with protected state.'},
        'unconditioned_packet_application': {
            'receipt_sha256': RECEIPTS[GLOBAL_PACKET], 'measured_application_sha256': RECEIPTS[MEASURED_APPLICATION],
            'packet_reduction_sha256': RECEIPTS[MIDDLE_PACKET], 'global_challenger_verified': False,
            'scope': 'One packet program samples the whole deployed prefix law on both bit arms. Transferring its bound to surviving handoffs can cost up to one additional prefix mismatch mass. The deployed bootstrap, complete resource bound and cryptographic correspondence require separate evidence.'},
        'conditioned_packet_application': {
            'receipt_sha256': RECEIPTS[CONDITIONED_PACKET], 'measured_application_sha256': RECEIPTS[MEASURED_APPLICATION],
            'packet_reduction_sha256': RECEIPTS[MIDDLE_PACKET], 'conditional_challenger_verified': False,
            'scope': 'One full application bound using packet allowances conditional on survival of all protected and public comparisons and on the complete public handoff history. It requires security for those selected challenger laws.'},
        'packet_bootstrap': selected_packet_bootstrap(evidence, paired['service_elf_sha256'], paired['client_elf_sha256']),
        'packet_reduction': {
            'receipt_sha256': RECEIPTS[MIDDLE_PACKET], 'packet_environment_sha256': RECEIPTS[PACKET_ENVIRONMENT],
            'packet_bound_sha256': RECEIPTS[PACKET_RISK], 'joint_application_sha256': RECEIPTS[JOINT_BUDGET],
            'deployment_game_verified': False,
            'scope': 'One adaptive packet driver implements both guessing orientations and accounts for each submitted channel call, including silent returns. Realizing the challenger, resource domain and runtime on a deployment requires separate evidence.'},
        'packet_game_bound': {
            'receipt_sha256': RECEIPTS[PACKET_RISK], 'game_sha256': risk['game_sha256'],
            'signed_expression_sha256': risk['expression_sha256'], 'primitive_families': evidence[PACKET_RISK]['primitive_families'],
            'runtime_envelope': {'receipt_sha256': RECEIPTS[PACKET_RUNTIME], 'aliases': timing['alias_count'],
                                 'cost_atoms': timing['distinct_operation_costs'], 'deployment_timings_verified': False},
            'hash_output_carrier': {'receipt_sha256': RECEIPTS[HASH_CARRIER], 'cardinality': carrier['carrier_cardinality'],
                                    'signed_term': carrier['signed_term'], 'interpretation': 'all 32-byte strings'},
            'exponent_collisions': {'receipt_sha256': RECEIPTS[EXPONENT_LAW], 'calls': exponent['exact_collision_calls'],
                                    'conditional_upper': exponent['conditional_upper'], 'deployment_entropy_verified': False},
            'deployment_estimate_verified': False,
            'scope': 'The pinned shared-bit packet expression in exact finite application units. Primitive estimates, driver feasibility and agreement with the deployed game require separate evidence.'},
    }


def signed_source_comparison(expected, inventory):
    missing = sorted(path for path in expected if path not in inventory)
    different = {path: inventory[path]['sha256'] for path, sha in expected.items()
                 if path in inventory and inventory[path]['sha256'] != sha}
    matched = sorted(path for path, sha in expected.items() if path in inventory and inventory[path]['sha256'] == sha)
    status = 'matched'
    if different:
        status = 'different'
    elif missing:
        status = 'incomplete'
    return {'status': status, 'matched': matched, 'absent': missing, 'different_signed_sha256': different}


def selected_montgomery_conversions(client, source, evidence):
    encode, decode, mont = (evidence[p] for p in (P384_MONT_ENCODE, P384_MONT_DECODE, P384_MONT_PRODUCT))
    window = evidence[P384_WINDOW]['linked_functions']
    raw = decode['linked_symbols']['bn_from_montgomery_word']
    if (any((article['client_sha256'], article['source_revision']) != (client, source) for article in (encode, decode))
            or encode['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_MONT_PRODUCT, P384_PRODUCTS)}
            or decode['parent_mont_product_sha256'] != RECEIPTS[P384_MONT_PRODUCT]
            or encode['required_word_reducer']['entry'] != raw[0] or encode['linked_symbols']['bn_from_montgomery_word'] != raw
            or mont['distinct_reverse_conversion_word_target'] != raw[0]
            or encode['linked_symbols']['bn_mul_mont'] != mont['linked_symbols']['bn_mul_mont']
            or decode['linked_symbols']['BN_from_montgomery'][2] != evidence[P384_AFFINE]['routine_sha256']['BN_from_montgomery']):
        raise ValueError('Montgomery conversions select a different client, multiplier or reducer')
    for article, name in ((encode, 'bn_to_mont_fixed_top'), (decode, 'bn_from_mont_fixed_top')):
        if article['linked_symbols'][name] != [window[name][k] for k in ('address', 'bytes', 'sha256')]:
            raise ValueError('Montgomery conversion misses the native order inversion call')
    if (decode['input_top_shapes_each_modulus'] != 13 or decode['exact_updates_each_modulus'] != 6
            or decode['wrapper_status_and_alias_shapes'] != 16 or decode['output_before_or_after_scratch'] is not True):
        raise ValueError('Montgomery decoding misses an input width or output layout')
    radix = int(mont['radix'], 16)
    for name in ('order', 'field'):
        cfg, forward, reverse = (a['parameters'][name] for a in (mont, encode, decode))
        modulus = int(cfg['modulus'], 16)
        # Conversion multiplies a canonical input by RR, also canonical. The
        # raw reducer can return a noncanonical word array outside this bound.
        if (reverse['modulus'] != cfg['modulus'] or reverse['n0'] != cfg['n0']
                or forward['rr_hex'] != cfg['rr'] or forward['radix_inverse_hex'] != cfg['radix_inverse']
                or not 0 <= int(cfg['rr'], 16) < modulus < radix
                or int(forward['reducer_input_upper_bound_exclusive']) != modulus*radix
                or int(reverse['canonical_input_limit_exclusive'], 16) != modulus*radix):
            raise ValueError('Montgomery parameters or product range differ at the conversion boundary')
        classes = encode['successful_classes'][name+'_selected']
        fixed = [row for row in classes if row['entry'] == 'bn_to_mont_fixed_top']
        widths = {(row['input_top'], row['layout']) for row in fixed}
        expected = {(n, layout) for n in range(7) for layout in ('separate', 'in-place')} | {(6, 'RR-input')}
        if (widths != expected or len(fixed) != len(expected) or any(row['rr_physical_top'] != 6 for row in fixed)
                or any(row['route'] != ('six-word' if row['input_top'] == 6 else 'integer-product') for row in fixed)
                or any(row['product_top'] != (0 if row['input_top'] == 0 else row['input_top'] + 6)
                       for row in fixed if row['route'] == 'integer-product')):
            raise ValueError('Montgomery forward conversion misses a selected input or physical RR width')
    return {'forward_entry': window['bn_to_mont_fixed_top']['address'], 'reverse_entry': window['bn_from_mont_fixed_top']['address'],
            'raw_reducer': raw[0], 'canonical_input_limit_exclusive': 'modulus * 2^384',
            'selected_rr_physical_limbs': 6, 'order_inverse_conversion_leaves_checked': True,
            'proof_sha256': {p: RECEIPTS[p] for p in (P384_MONT_ENCODE, P384_MONT_DECODE)}}


def selected_inverse_schedule(client, source, evidence):
    inverse, window = (evidence[p] for p in (P384_INVERSE, P384_WINDOW))
    exponent = int(inverse['exponent_hex'], 16)
    order = int(evidence[P384_ORDER]['selected_order_hex'], 16)
    schedule = window['schedule']
    digits = [(exponent >> (5 * i)) & 31 for i in reversed(range(77))]
    if ((window['client_sha256'], window['source_revision']) != (client, source)
            or window['inputs_sha256'][P384_INVERSE] != RECEIPTS[P384_INVERSE]
            or window['linked_functions']['bn_mod_exp_mont_fixed_top'] != inverse['linked_functions']['bn_mod_exp_mont_fixed_top']
            or window['hol_theorem'] != 'P384_WINDOW_INVERSE' or window['exponent_hex'] != inverse['exponent_hex']
            or schedule['digits'] != digits or (schedule['leading_width'], schedule['five_bit_windows']) != (4, 76)
            or schedule['six_word_core_calls'] != schedule['total_products'] or schedule['total_products'] != 486
            or schedule['nonnegative_six_limb_operand_checks'] != 2 * schedule['total_products']
            or (int(schedule['context_n0_required_hex'], 16) * order + 1) % 2**64 != 0):
        raise ValueError('inverse window selects a different exponent, schedule or native multiply')
    return {'fixed_window_theorem': window['hol_theorem'], 'six_limb_products': schedule['six_word_core_calls'],
            'leading_bits': schedule['leading_width'], 'five_bit_windows': schedule['five_bit_windows'],
            'conversions': selected_montgomery_conversions(client, source, evidence)}


def selected_short_products(client, source, evidence):
    short, raw = evidence[P384_MONT_SHORT], evidence[P384_MONT_PRODUCT]
    decode = evidence[P384_MONT_DECODE]
    symbols = short['linked_symbols']
    widths = {(a, b) for a in range(7) for b in range(7)} - {(6, 6)}
    if ((short['client_sha256'], short['source_revision']) != (client, source)
            or short['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_MONT_ENCODE, P384_MONT_DECODE)}
            or symbols['bn_mul_mont_fixed_top'] != raw['linked_symbols']['bn_mul_mont_fixed_top']
            or symbols['bn_from_montgomery_word'] != decode['linked_symbols']['bn_from_montgomery_word']
            or symbols['ossl_ec_GFp_mont_field_mul'][2] != evidence[P384_AFFINE]['routine_sha256']['ossl_ec_GFp_mont_field_mul']
            or {tuple(w) for w in short['distinct_factor_physical_top_pairs']} != widths
            or short['same_source_square_tops'] != list(range(6))
            or set(short['word_reducer_old_tops']) != {0, *range(2, 12)}
            or max(short['word_reducer_old_tops']) >= decode['input_top_shapes_each_modulus']
            or short['routed_classes']['field/ossl_ec_GFp_mont_field_mul'] != 156
            or short['routed_classes']['field/ossl_ec_GFp_mont_field_sqr'] != 12
            or short['proven_distinct_object_layouts'] != ['separate output', 'overwrite left', 'overwrite right']
            or short['proven_same_object_layouts'] != ['separate output', 'overwrite source']):
        raise ValueError('short Montgomery product omits a scalar width, alias or field call')
    return {'proof_sha256': RECEIPTS[P384_MONT_SHORT], 'distinct_operand_width_pairs': len(widths),
            'same_operand_short_widths': short['same_source_square_tops']}


def selected_montgomery_context(client, source, evidence):
    context, mont, encode, decode = (evidence[p] for p in (
        P384_MONT_CONTEXT, P384_MONT_PRODUCT, P384_MONT_ENCODE, P384_MONT_DECODE))
    order = evidence[P384_ORDER]
    parents = (P384_ORDER, P384_MONT_PRODUCT, P384_WIDE)
    constructors = ('EC_GROUP_new_by_curve_name_ex', 'EC_GROUP_set_generator', 'EC_GROUP_copy',
                    'EC_GROUP_dup', 'EC_KEY_set_group')
    calls = [name for name, _ in context['linked_execution']['named_and_copied']['public_calls_and_instructions']]
    if ((context['client_sha256'], context['source_revision']) != (client, source)
            or context['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(context['linked_symbols'][name][2] != order['routine_sha256'][name] for name in constructors)
            or calls != ['EC_GROUP_new_by_curve_name', 'EC_GROUP_dup', 'EC_KEY_set_group', 'EC_KEY_get0_group']
            or context['storage_model']['relative_to_concrete_addresses'] is not True):
        raise ValueError('Montgomery context selects a different named group, key attachment or allocation scope')
    for name in ('field', 'order'):
        values = context['contexts'][name]
        required = mont['parameters'][name]
        if (int(values['modulus_hex'], 16) != int(required['modulus'], 16)
                or int(values['n0_hex'], 16) != int(decode['parameters'][name]['n0'], 16)
                or int(values['rr_hex'], 16) != int(encode['parameters'][name]['rr_hex'], 16)
                or values['natural_rr_limbs'] != encode['parameters'][name]['rr_significant_limbs']
                or (values['n0_high'], values['ri'], values['modulus_top'], values['rr_top'],
                    values['rr_sign'], values['modulus_sign']) != (0, 384, 6, 6, 0, 0)):
            raise ValueError('Montgomery context has a different correction, modulus, radix or physical RR width')
    group = context['group_fields']
    prime = int(mont['parameters']['field']['modulus'], 16)
    radix = int(mont['radix'], 16)
    curve_b = int(evidence[P384_POINT_DOUBLE]['curve_b_hex'], 16)
    if ((group['field_context_offset'], group['order_context_offset']) != (120, 144)
            or (group['a_is_minus3'], group['precomputation_tag']) != (1, 0)
            or group['precomputation_pointer_is_null'] is not True
            or int(group['a_montgomery_hex'], 16) != -3 * radix % prime
            or int(group['b_montgomery_hex'], 16) != curve_b * radix % prime
            or int(group['one_montgomery_hex'], 16) != radix % prime):
        raise ValueError('Montgomery context group coefficients or generator precomputation differ')
    return {'proof_sha256': RECEIPTS[P384_MONT_CONTEXT], 'construction_calls': calls,
            'field_and_order_rr_physical_limbs': 6, 'heap_model': context['storage_model']['heap'],
            'universal_allocator_placement_proved': False}


def selected_montgomery_product(client, source, evidence):
    mont, window, affine = (evidence[p] for p in (P384_MONT_PRODUCT, P384_WINDOW, P384_AFFINE))
    raw = mont['linked_symbols']
    functions = window['linked_functions']
    radix = int(mont['radix'], 16)
    moduli = {'order': int(evidence[P384_ORDER]['selected_order_hex'], 16),
              'field': int(affine['arithmetic']['field_prime_hex'], 16)}
    parameters = mont['parameters']
    if ((mont['client_sha256'], mont['source_revision']) != (client, source)
            or mont['parent_products_sha256'] != RECEIPTS[P384_PRODUCTS]
            or any(raw[k] != [functions[k]['address'], functions[k]['bytes'], functions[k]['sha256']]
                   for k in ('bn_mul_mont', 'bn_mul_mont_fixed_top'))
            or raw['BN_mod_mul_montgomery'][2] != affine['routine_sha256']['BN_mod_mul_montgomery']
            or radix != 2**384 or set(parameters) != set(moduli)):
        raise ValueError('Montgomery product selects a different multiplier, modulus set or radix')
    for name, modulus in moduli.items():
        values = parameters[name]
        if (int(values['modulus'], 16) != modulus
                or int(values['n0'], 16) != -pow(modulus, -1, 2**64) % 2**64
                or int(values['radix_inverse'], 16) != pow(radix, -1, modulus)
                or int(values['rr'], 16) != radix**2 % modulus):
            raise ValueError('Montgomery parameters differ from the group order or field prime')
    if (int(parameters['order']['n0'], 16) != int(window['schedule']['context_n0_required_hex'], 16)
            or (mont['machine_rows'], mont['final_selects'], mont['wrapper_success_abis']) != (30, 10, 10)
            or mont['short_top_fallback_dispatch_classes'] != 48):
        raise ValueError('Montgomery product does not cover the six-word caller shapes')
    return {'radix_bits': 384, 'raw_entry': raw['bn_mul_mont'][0],
            'moduli': list(moduli), 'required_operand_tops': [6, 6],
            'group_construction': selected_montgomery_context(client, source, evidence),
            'short_operand_arithmetic_proved': True, 'short_operand_proof': selected_short_products(client, source, evidence)}


def selected_field_addition(client, source, evidence):
    add, point = (evidence[p] for p in (P384_FIELD_ADD, P384_POINT_MUL))
    parents = (P384_PRODUCTS, P384_POINT_MUL, P384_WNAF)
    sites = {'ossl_ec_GFp_simple_add': ['0x3d3b20', '0x3d3b38'],
             'ossl_ec_GFp_simple_dbl': ['0x3d3e50', '0x3d3e68', '0x3d3ec0', '0x3d3f60']}
    if ((add['client_sha256'], add['source_revision']) != (client, source)
            or add['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or add['field_prime_hex'] != evidence[P384_AFFINE]['arithmetic']['field_prime_hex']
            or add['linked_symbols']['bn_correct_top'] != evidence[P384_PRODUCTS]['linked_symbols']['bn_correct_top']
            or add['point_call_sites'] != sites
            or any(add['linked_symbols'][name][2] != point['routine_sha256'][name] for name in sites)):
        raise ValueError('field addition selects a different modulus, point call or normalization')
    return {'proof_sha256': RECEIPTS[P384_FIELD_ADD], 'entry': add['linked_symbols']['BN_mod_add_quick'][0],
            'point_call_sites': sites}


def selected_field_subtraction(client, source, evidence):
    sub = evidence[P384_FIELD_SUB]
    parents = (P384_FIELD_ADD, P384_SCALARS, P384_POINT_MUL, P384_WNAF)
    symbols = sub['linked_symbols']
    point = evidence[P384_POINT_MUL]['routine_sha256']
    sites = {'ossl_ec_GFp_simple_add': ['0x3d39c4', '0x3d39dc', '0x3d3c3c', '0x3d3c68', '0x3d3cd8'],
             'ossl_ec_GFp_simple_dbl': ['0x3d3ed8', '0x3d4084', '0x3d40cc', '0x3d4104'],
             'ossl_ec_GFp_simple_invert': ['0x3d4198']}
    if ((sub['client_sha256'], sub['source_revision']) != (client, source)
            or sub['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or int(sub['field_prime_hex'], 16) != int(evidence[P384_FIELD_ADD]['field_prime_hex'], 16)
            or sub['point_call_sites'] != sites or symbols['BN_usub']['sha256'] != point['BN_usub']
            or any(symbols[k]['sha256'] != point[k] for k in sites)
            or any(symbols['BN_mod_sub_quick']['sha256'] != evidence[p]['routine_sha256']['BN_mod_sub_quick']
                   for p in (P384_POINT_ADD, P384_POINT_DOUBLE))
            or any(sub['scope'][k] is not True for k in ('canonical_nonnegative_field_inputs',
                   'covers_in_place_either_input', 'requires_successful_preserving_expansion'))):
        raise ValueError('field subtraction differs on the modulus, linked point calls or required storage')
    return {'proof_sha256': RECEIPTS[P384_FIELD_SUB], 'subtraction_entry': symbols['BN_mod_sub_quick']['pc'],
            'negation_entry': symbols['BN_usub']['pc'], 'point_call_sites': sites}


def selected_signed_digits(client, evidence):
    recoder, point = (evidence[p] for p in (P384_WNAF, P384_POINT_MUL))
    theorem = recoder['exported_theorem']
    parents = (COSE_SIGNATURE, P384_PRODUCTS)
    symbols = recoder['linked_symbols']
    ranges = [(0, 19, 1), (20, 69, 2), (70, 299, 3), (300, 384, 4)]
    windows = [{'minimum_bits': lo, 'maximum_bits': hi, 'width': w, 'odd_table_entries': 2**(w-1)}
               for lo, hi, w in ranges]
    if (recoder['client_sha256'] != client or recoder['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or recoder['ordinary_caller_windows'] != windows
            or theorem['name'] != 'recoding::native_return'
            or (theorem['maximum_scalar_bits'], theorem['maximum_emitted_bytes']) != (384, 385)
            or theorem['ordinary_bit_length_object_premise'] != 'BN_FLG_CONSTTIME clear on a normalized nonnegative BIGNUM'
            or any(theorem['primary_call'] != r['recoder_call']
                   or int(theorem['bit_length_return'], 16) != int(r['bit_length_call'], 16) + 4
                   for r in point['recoding_rows'])
            or symbols['ossl_ec_wNAF_mul']['address'] != point['selected_mul']
            or any(symbols[k]['sha256'] != point['routine_sha256'][k]
                   for k in ('ossl_ec_wNAF_mul', 'bn_compute_wNAF', 'BN_num_bits'))
            or symbols['BN_num_bits']['sha256'] != evidence[P384_ORDER]['routine_sha256']['BN_num_bits']):
        raise ValueError('signed-digit recoding selects a different scalar bound, window or linked routine')
    flags = evidence[P384_SCALAR_FLAGS]
    scope = flags['scope']
    if (flags['client_sha256'] != client or flags['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_WNAF, P384_POINT_MUL)}
            or flags['original_recoding_rows'] != point['recoding_rows']
            or flags['internal_bit_length_call'] != '0x3b5888'
            or set(flags['linked_symbols']) != {'BN_num_bits', 'bn_compute_wNAF', 'ossl_ec_wNAF_mul'}
            or any(v != symbols[k] for k, v in flags['linked_symbols'].items())
            or scope['maximum_signed_digit_bytes'] != theorem['maximum_emitted_bytes']
            or scope['flag_mask'] != 4 or scope['flag_clearance_required'] is not False
            or scope['requires_readable_capacity_when_flagged'] is not True or scope['requires_top_le_capacity'] is not True
            or scope['capacity_limbs'] != [0, 2**31-1] or scope['top_limbs'] != [0, 6]
            or 'objects::native_recoder' not in scope['exports']):
        raise ValueError('scalar flags evidence selects a different object layout, caller or recoder')
    return {'theorem': theorem['name'], 'maximum_emitted_bytes': theorem['maximum_emitted_bytes'],
            'ordinary_bit_length_object_premise': theorem['ordinary_bit_length_object_premise'],
            'both_flags': {'theorem': 'objects::native_recoder', 'requires_readable_capacity_when_flagged': True,
                           'flag_clearance_required': False, 'proof_sha256': RECEIPTS[P384_SCALAR_FLAGS]}}


def selected_accumulator_errors(client, source, evidence):
    article = evidence[P384_ACCUMULATOR_ERRORS]
    callers = evidence[P384_ADD_ERRORS]['callers']
    tables = evidence[P384_POINT_MUL]['table_setups']
    frame, returns = article['loop_frame'], article['returns_by_window']
    if ((article['client_sha256'], article['source_revision']) != (client, source)
            or article['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_ADD_ERRORS, P384_POINT_MUL)}
            or article['point_add_call'] != callers['add_calls']['accumulator']
            or frame['framed_calls'][article['point_add_call']] != 'EC_POINT_add'
            or frame['only_add_predecessor_tests_w19_zero'] is not True or frame['group_register_unchanged'] is not True
            or frame['preserved_registers'] != ['x23', 'x25', 'x26', 'x29', 'sp']
            or frame['native_caller_stores'] != 0 or returns.keys() != tables.keys()
            or (article['error_return_pc'], article['verifier_signed_status']) !=
               (callers['callback_ret'], callers['verifier_signed_int'])):
        raise ValueError('accumulator failure frame differs from the linked call or its cleanup')
    for widths, setup in tables.items():
        row = returns[widths]
        if (row['released_points'], row['released_arrays'], row['released_contexts']) != (
                2 + sum(setup['table_sizes']), 7, 1):
            raise ValueError('accumulator failure frame lost an owned allocation')
    return {'proof_sha256': RECEIPTS[P384_ACCUMULATOR_ERRORS], 'window_width_pairs': len(returns),
            'any_reached_accumulator_addition': True, 'verifier_signed_status': article['verifier_signed_status']}


def selected_point_add_errors(client, source, evidence):
    errors, add, mul, verdict = (evidence[p] for p in (P384_ADD_ERRORS, P384_POINT_ADD, P384_POINT_MUL, P384_VERDICT))
    parents = (P384_POINT_ADD, P384_POINT_MUL, P384_POINT_DOUBLE, P384_VERDICT)
    failures = errors['add']
    sites = failures['sites']
    if ((errors['client_sha256'], errors['source_revision']) != (client, source)
            or errors['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or errors['staged_original_sha256'] != add['sources_sha256']['proof/client-p384-point-add/native_add.py']
            or failures['cases'].keys() != add['paths'].keys()
            or not {'ossl_ec_GFp_simple_dbl@0x3d3a18', 'ossl_ec_GFp_simple_dbl@0x7000000'}.issubset(sites)
            or len(evidence[P384_POINT_DOUBLE]['checked_failure_paths']) != 76
            or failures['distinct_helper_continuations'] != len(sites) or len(sites) != 44
            or failures['failure_cases'] != sum(failures['cases'].values())
            or sum(v['cases'] for v in sites.values()) != failures['failure_cases']
            or failures['failure_cases'] != 1495):
        raise ValueError('point-addition error coverage differs from the original helper continuations')
    callers = errors['callers']
    resources = {}
    for widths, setup in mul['table_setups'].items():
        table_size = sum(setup['table_sizes'])
        for call_index in range(1, table_size - 1):
            key = 'table_' + widths.replace(',', '_') + f'_{call_index}'
            resources[key] = (table_size + 2, 7, 1, call_index)
    table_count = len(resources)
    resources.update(digit_row_0=(4, 7, 1, 1), digit_row_1=(4, 7, 1, 1))
    fields = ('released_points', 'released_arrays', 'released_contexts', 'calls_before_fault')
    if (callers['verifier_signed_int'] != -1 or callers['native_callback'] != 'ossl_ecdsa_simple_verify_sig'
            or callers['add_calls'] != {'odd_table': '0x3c9844', 'accumulator': '0x3c98f8'}
            or int(callers['multiply_status_branch'], 16) != int(mul['callback']['point_mul_call'], 16) + 4
            or (callers['error_assignment'], callers['callback_ret']) != ('0x3cbb80', '0x3cbac4')
            or set(callers['scratch_flag_checks']) != {'frame', 'pool', 'allocation'}
            or callers['cases'].keys() != resources.keys()
            or any(tuple(callers['cases'][name][k] for k in fields) != counts for name, counts in resources.items())):
        raise ValueError('point-addition error lost the verifier return or an owned-resource cleanup')
    outcomes = verdict['cases_by_point_length']['49']
    return {'proof_sha256': RECEIPTS[P384_ADD_ERRORS], 'failed_helper_continuations': len(sites),
            'precomputation_additions': table_count, 'accumulator_examples': 2,
            'verifier_status': callers['verifier_signed_int'], 'offer_rejection': outcomes['negative']['end'],
            'error_allocation_failure': outcomes['negative_allocation_failure']['end'],
            'failed_output_may_be_partially_written': True,
            'accumulator_history': selected_accumulator_errors(client, source, evidence)}


def selected_field_shifts(client, source, evidence):
    shift = evidence[P384_FIELD_SHIFT]
    add, double = (evidence[p]['routine_sha256'] for p in (P384_POINT_ADD, P384_POINT_DOUBLE))
    coefficients = evidence[P384_MONT_CONTEXT]['group_fields']
    parents = (P384_FIELD_SUB, P384_PRODUCTS, P384_SCALAR_FLAGS, P384_POINT_ADD, P384_POINT_DOUBLE, P384_MONT_CONTEXT)
    sites = {'ossl_ec_GFp_simple_add': {'0x3d3c50': 1}, 'ossl_ec_GFp_simple_dbl': {
        '0x3d3e38': 1, '0x3d3f0c': 1, '0x3d3f48': 1, '0x3d3ff0': 1, '0x3d4040': 2, '0x3d4054': 1, '0x3d40b4': 3}}
    helpers = shift['linked_symbols']
    if ((shift['client_sha256'], shift['source_revision']) != (client, source)
            or shift['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or int(shift['field_prime_hex'], 16) != int(evidence[P384_AFFINE]['arithmetic']['field_prime_hex'], 16)
            or shift['point_call_sites'] != sites or shift['excluded_named_group_site'] != '0x3d3f48'
            or (coefficients['a_is_minus3'], coefficients['a_is_minus3_offset']) != (1, 112)
            or helpers['BN_mod_lshift_quick']['sha256'] != double['BN_mod_lshift_quick']
            or any(helpers['BN_mod_lshift1_quick']['sha256'] != row['BN_mod_lshift1_quick'] for row in (add, double))):
        raise ValueError('field shift differs on the modulus, linked helper or selected point calls')
    return {'proof_sha256': RECEIPTS[P384_FIELD_SHIFT], 'reachable_point_calls': 7, 'left_shift_amounts': [1, 2, 3]}


def selected_field_half(client, source, evidence):
    half, add = evidence[P384_FIELD_HALF], evidence[P384_POINT_ADD]
    parents = (P384_POINT_ADD, P384_FIELD_SUB, P384_FIELD_ADD)
    calls = {'BN_mod_sub_quick': '0x3d3cd8', 'BN_is_odd': '0x3d3ce4',
             'BN_add': '0x3d3cf8', 'BN_rshift1': '0x3d3d08'}
    algebra = half['parent_HOL']
    scope = half['scope']
    if ((half['client_sha256'], half['source_revision']) != (client, source)
            or half['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or int(half['field_prime_hex'], 16) != int(add['field_prime'], 16)
            or half['selected_caller']['original_calls'] != calls
            or any(half['linked_symbols'][k]['sha256'] != add['routine_sha256'][k] for k in calls)
            or algebra['article_sha256'] != add['field_theorems']['article_sha256']
            or set(algebra['closed_theorems']) != {'LINKED_ADD_CODING_HALF', 'P384_ODD_FIELD_HALF'}
            or scope['field_input_widths_in_words'] != list(range(7)) or scope['native_shift_widths_in_words'] != list(range(8))
            or scope['separate_disjoint_or_exact_alias'] is not True
            or scope['slow_expansion_requires_abi_preserving_live_words'] is not True
            or half['pinned_full_point_replay'] != add['public_vectors']):
        raise ValueError('field halving selects a different coordinate, physical width or odd correction')
    return {'proof_sha256': RECEIPTS[P384_FIELD_HALF], 'max_intermediate_words': 7, 'final_shift': calls['BN_rshift1']}


def selected_point_methods(client, source, evidence):
    add, double, mul = (evidence[p] for p in (P384_POINT_ADD, P384_POINT_DOUBLE, P384_POINT_MUL))
    field = evidence[P384_FIELD_ADD]
    field_products = evidence[P384_MONT_SHORT]['linked_symbols']
    prime = int(field['field_prime_hex'], 16)
    table = mul['group_method']
    if (any((a['client_sha256'], a['source_revision']) != (client, source) for a in (add, double))
            or add['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_POINT_MUL, P384_AFFINE)}
            or double['parents_sha256'] != {P384_POINT_MUL: RECEIPTS[P384_POINT_MUL]}
            or (add['group_method'], double['method_table']) != (table, table)
            or int(add['field_prime'], 16) != prime or int(double['field_prime_hex'], 16) != prime
            or (add['public_double_entry'], add['selected_double']) != (double['public_entry'], double['simple_entry'])):
        raise ValueError('native point operations differ on the group, field or doubling destination')
    for article, slot, entry, public_name in ((add, '160', add['selected_add'], 'EC_POINT_add'),
                                               (double, '168', double['simple_entry'], 'EC_POINT_dbl')):
        method = mul['method_slots'][slot]
        if (article['method_slots'][slot] != method
                or article['routine_sha256'][method] != mul['routine_sha256'][method]
                or article['routine_sha256'][public_name] != mul['routine_sha256'][public_name]
                or [entry, article['routine_sha256'][method]] != field['linked_symbols'][method][::2]
                or article['routine_sha256']['BN_mod_add_quick'] != field['linked_symbols']['BN_mod_add_quick'][2]
                or any(article['routine_sha256'][k] != field_products[k][2]
                       for k in ('ossl_ec_GFp_mont_field_mul', 'ossl_ec_GFp_mont_field_sqr'))):
            raise ValueError('native point operations differ from the selected method slot or field helper')
    algebra, duplication = add['field_theorems'], double['field_theorems']
    shared_article = 'proof/client-p384-point-double/algebra.py'
    if (add['sources_sha256'][shared_article] != double['sources_sha256'][shared_article]
            or set(algebra['native_chord_programs']) != {'00', '01', '10', '11'}
            or not {f'LINKED_P384_ADD_TRACE_{z}' for z in ('00', '01', '10', '11')}.issubset(algebra['closed_theorems'])
            or not {'LINKED_ADD_SELECTED', 'LINKED_ADD_EQUAL', 'LINKED_ADD_OPPOSITE', 'LINKED_ADD_INFINITY',
             'P384_ODD_FIELD_HALF', 'LINKED_ADD_CODING_HALF'}.issubset(algebra['closed_theorems'])
            or not {'LINKED_P384_UNIT_TRACE', 'LINKED_P384_NONUNIT_TRACE', 'LINKED_P384_DOUBLE_SELECTED',
                    'LINKED_P384_DOUBLE_INFINITY'}.issubset(duplication['closed'])
            or add['success_cases'] != len(add['paths']) or add['success_cases'] != 82
            or algebra['original_group_theorem'] != 'WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL'
            or duplication['original_group_law'] != 'WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL'):
        raise ValueError('native addition or doubling lacks a selected P-384 group-law case')
    return {'add': add['selected_add'], 'double': double['simple_entry'],
            'addition_errors': selected_point_add_errors(client, source, evidence),
            'field_left_shifts': selected_field_shifts(client, source, evidence),
            'coordinate_halving': selected_field_half(client, source, evidence),
            'addition_theorem': 'LINKED_ADD_SELECTED', 'doubling_theorem': 'LINKED_P384_DOUBLE_SELECTED',
            'proof_sha256': {p: RECEIPTS[p] for p in (P384_POINT_ADD, P384_POINT_DOUBLE)}}


def selected_field_inversion(client, source, evidence):
    inverse, batch, affine, context = (evidence[p] for p in (
        P384_FIELD_INVERSION, P384_BATCH_AFFINE, P384_AFFINE, P384_MONT_CONTEXT))
    prime = int(affine['arithmetic']['field_prime_hex'], 16)
    methods = ('ossl_ec_GFp_mont_field_inv', 'BN_mod_exp_mont')
    parents = (P384_AFFINE, P384_BATCH_AFFINE, P384_SCALARS, P384_WINDOW,
               P384_MONT_PRODUCT, P384_MONT_ENCODE, P384_MONT_DECODE, P384_MONT_CONTEXT)
    if ((inverse['client_sha256'], inverse['source_revision']) != (client, source)
            or inverse['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or int(inverse['modulus_hex'], 16) != prime or int(inverse['exponent_hex'], 16) != prime - 2
            or int(context['contexts']['field']['modulus_hex'], 16) != prime
            or inverse['callback_callsite'] != batch['exponentiation_call']
            or any(inverse['linked_symbols'][k][2] != affine['routine_sha256'][k]
                   or inverse['linked_symbols'][k][2] != batch['routine_sha256'][k] for k in methods)
            or inverse['canonical_input_top'] != [0, 6] or inverse['flag_masks_checked'] != 8
            or inverse['flag_fields'] != ['exponent', 'base', 'modulus']
            or inverse['actual_callback_flag_masks'] != [[0, b, m] for b in (0, 4) for m in (0, 4)]
            or (inverse['pool_return_flags']['success_mask'], inverse['pool_return_flags']['success_flag_store']) !=
               ('0xfffffffb', '0x3a32b4')
            or (inverse['zero_callback_result'], inverse['positive_callback_result']) != (0, 1)
            or set(inverse['storage_models']) != {'fresh', 'retained', 'moving-growth'}
            or inverse['fixed_input_output_aliases'] != 2 or inverse['fixed_stack_mod64'] != [0, 16, 32, 48]
            or not {'FIELD_POWER_STEP', 'FIELD_POWER_DECODE', 'FIELD_POWER_ZERO', 'FIELD_POWER_INVERSE'}.issubset(
                inverse['field_hol_theorems'])
            or (inverse['sliding_schedule']['products'], inverse['sliding_schedule']['bit_queries']) != (460, 387)
            or inverse['fixed_schedule']['total_products'] != 486):
        raise ValueError('field inversion selects a different modulus, exponent, native scanner or coordinate consumer')
    return {'proof_sha256': RECEIPTS[P384_FIELD_INVERSION], 'native_call': inverse['callback_callsite'],
            'ordinary_products': 460, 'fixed_window_products': 486,
            'positive_input_result': 'ordinary modular inverse of the supplied residue'}


def selected_batch_affine(client, source, evidence):
    batch, mul, affine = (evidence[p] for p in (P384_BATCH_AFFINE, P384_POINT_MUL, P384_AFFINE))
    parents = (P384_POINT_MUL, P384_MONT_CONTEXT, P384_AFFINE)
    call = batch['caller']
    tables = sorted({sum(row['table_sizes']) for row in mul['table_setups'].values()})
    method = mul['method_slots']['216']
    powers = ('ossl_ec_GFp_mont_field_inv', 'BN_mod_exp_mont')
    proofs = {'LINKED_BATCH_ALL_RECIPROCALS', 'LINKED_BATCH_DOUBLE_ENCODE', 'LINKED_BATCH_AFFINE', 'LINKED_BATCH_P384_RADIX'}
    if ((batch['client_sha256'], batch['source_revision']) != (client, source)
            or batch['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or (call['call'], call['return_to'], call['method_table'], call['method_slot']) !=
               ('0x3c9880', '0x3c9884', mul['group_method'], 216)
            or batch['method_slots']['216'] != method or batch['routine_sha256'][method] != mul['routine_sha256'][method]
            or batch['selected_caller_counts'] != tables or not proofs.issubset(batch['hol']['closed'])
            or batch['encodings'] != ['0x3d4978', '0x3d4998'] or batch['exponentiation_call'] != '0x3cc9d8'
            or any(batch['routine_sha256'][name] != affine['routine_sha256'][name] for name in powers)):
        raise ValueError('batch affine proof differs on the group table, reciprocal or coordinate conversion')
    return {'proof_sha256': RECEIPTS[P384_BATCH_AFFINE], 'table_sizes': tables,
            'ordinary_inversion_call': batch['exponentiation_call'], 'preserves_points_on_success': True,
            'field_inversion': selected_field_inversion(client, source, evidence)}


def selected_blinding_storage(client, source, evidence):
    storage, blind = evidence[P384_BLIND_STORAGE], evidence[P384_POINT_BLIND]
    parents = {**blind['parents_sha256'], P384_POINT_BLIND: RECEIPTS[P384_POINT_BLIND], P384_FIELD_SUB: RECEIPTS[P384_FIELD_SUB]}
    reserve = storage['resource_invariant']
    limits = {'destination_words_each': 6, 'first_free_bignum_words': 12, 'extra_descriptor_words': 0,
              'unused_pool_descriptors': 2, 'unused_frame_slots': 2, 'pool_offset_min': 1, 'pool_offset_max': 14,
              'active_depth_max': 0x3ffffffd, 'after_successful_nonzero_draw': True}
    expected = {'encode': {(a, 6) for a in range(1, 7)}, 'mul': {(a, b) for a in range(7) for b in range(7)},
                'sqr': {(a, a) for a in range(7)}}
    if ((storage['client_sha256'], storage['source_revision']) != (client, source)
            or storage['parents_sha256'] != parents or reserve != limits
            or storage['native']['fresh_x_y_z_temp_next_capacities'] != [6, 6, 3, 0, 0]):
        raise ValueError('blinding storage conditions or the fresh caller observation differ')
    for suffix, pairs in expected.items():
        name = 'ossl_ec_GFp_mont_field_' + suffix
        if (storage['linked_symbols'][name] != blind['linked_symbols'][name]
                or set(storage['checked_helper_shapes'][name]) != {f'{a}/{b}' for a, b in pairs}):
            raise ValueError('blinding storage misses a numerical helper or operand width')
    growth = evidence[P384_BLIND_GROWTH]
    capacity = growth['sufficient_resources']
    budget = growth['budget']
    parents = {**storage['parents_sha256'], **{p: RECEIPTS[p] for p in (P384_BLIND_STORAGE, P384_BLIND_CALLER)}}
    if ((growth['client_sha256'], growth['source_revision']) != (client, source)
            or growth['parents_sha256'] != parents or growth['caller_site'] != evidence[P384_BLIND_CALLER]['native']['caller_site']
            or any(growth['linked_symbols'][n] != storage['linked_symbols'][n] for n in
                   ('ossl_ec_GFp_mont_field_mul', 'ossl_ec_GFp_mont_field_sqr', 'BN_CTX_get', 'BN_CTX_end'))
            or growth['services']['pool_initial_used_residues'] != list(range(16))
            or growth['services']['pool_reborrow_after_growth'] is not True
            or (capacity['spare_frame_indexes'], capacity['spare_pool_descriptors']) != (2, 2)
            or budget != {'abstract_bound_attained': True, 'maximum_new_limb_allocations': 7,
                          'maximum_sum_new_limb_bytes': 424, 'maximum_output_moves_per_object': 1, 'maximum_total_product_moves': 2}):
        raise ValueError('blinding growth selects different allocation limits, pool behavior or field helpers')
    return {'proof_sha256': RECEIPTS[P384_BLIND_STORAGE], 'sufficient_arithmetic_entry_storage': reserve,
            'full_caller_establishes_reservation_proved': False,
            'growth_on_success': {'proof_sha256': RECEIPTS[P384_BLIND_GROWTH], 'allocation_budget': budget,
                                  'required_resources': capacity, 'heap_availability_proved': False}}


def selected_blinding_caller(client, source, evidence):
    caller = evidence[P384_BLIND_CALLER]
    native = caller['native']
    parents = (P384_BATCH_AFFINE, P384_BLIND_STORAGE, P384_EQUATION, P384_POINT_BLIND,
               P384_POINT_MUL, P384_PRODUCTS, P384_WNAF)
    theorems = {'FIRST_USE_COUNT', 'VALID_Q_SCALAR', 'FINITE_ODD_TABLE_POINT',
                'ONE_NORMALIZED_Z_WIDTH', 'FIRST_USE_CRYPTOVERIFY'}
    if ((caller['client_sha256'], caller['source_revision']) != (client, source)
            or caller['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or native['caller_site'] != evidence[P384_POINT_BLIND]['wnaf_blinding_call']
            or (native['row_cases'], native['initialized_empty_at_window_pairs']) != (144, 16)
            or (native['copy_to_wrapper_caller_stores'], native['copy_to_wrapper_instructions']) != (0, 6)
            or not theorems.issubset(caller['hol']['closed'])):
        raise ValueError('blinding caller selects different scalar rows or lacks the one-use theorem')
    archive = caller['public_replay']['archived_signature_schedules']
    links = evidence[CLIENT_CERTIFICATES]['archive']['cpus']['max']['links']
    if ({r['case'] for r in archive} != {edge['child'] for edge in links} | {'COSE'}
            or any(r['caller_invocations'] != 1 for r in archive)):
        raise ValueError('blinding caller schedules differ for the archived signatures')
    return {'proof_sha256': RECEIPTS[P384_BLIND_CALLER], 'calls_on_completed_valid_scalar_path': 1,
            'first_table_point_finite_and_affine_normalized': True,
            'caller_establishes_arithmetic_reservation_proved': False}


def selected_coordinate_blinding(client, source, evidence):
    blind, mul = evidence[P384_POINT_BLIND], evidence[P384_POINT_MUL]
    parents = (P384_POINT_MUL, P384_POINT_DOUBLE, P384_SCALAR_FLAGS, P384_MONT_CONTEXT,
               P384_MONT_PRODUCT, P384_MONT_ENCODE, P384_MONT_DECODE, P384_MONT_SHORT)
    method = mul['method_slots']['408']
    prime = int(evidence[P384_AFFINE]['arithmetic']['field_prime_hex'], 16)
    calls = blind['completed_field_calls']
    if ((blind['client_sha256'], blind['source_revision']) != (client, source)
            or blind['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or blind['wnaf_blinding_call'] != '0x3c9998' or blind['group_method'] != mul['group_method']
            or blind['relro_slots']['408'] != [method, blind['linked_symbols'][method][0]]
            or blind['linked_symbols'][method][2] != mul['routine_sha256'][method]
            or int(blind['selected_prime_hex'], 16) != prime or blind['nonzero_lambda_tops'] != list(range(1, 7))
            or calls != ['BN_to_montgomery'] + ['BN_mod_mul_montgomery'] * 5
            or not {'BLIND_LINKED_P384', 'BLIND_LINKED_POINT', 'BLIND_DECODE_MONT_PRODUCT'}.issubset(blind['hol']['closed'])):
        raise ValueError('coordinate blinding selects a different method, field or projective computation')
    paths = blind['classified_returns']
    completed = {'return': 1, 'field_entries_reached': 6, 'point_flag': 'cleared'}
    untouched = {'return': 1, 'field_entries_reached': 0, 'point_flag': 'preserved'}
    if (paths['done'] != completed or paths['repeat'] != completed or paths['rng'] != untouched
            or paths['scratch'] != {**untouched, 'return': 0}
            or any(paths[f'field-{i}'] != {'return': 1, 'field_entries_reached': i + 1, 'point_flag': 'preserved'}
                   for i in range(6))):
        raise ValueError('coordinate blinding return status differs on a draw, scratch or field failure')
    return {'proof_sha256': RECEIPTS[P384_POINT_BLIND], 'preserves_point_on_completed_rescaling': True,
            'point_preservation_from_success_status_alone': False,
            'rng_failure_retains_input_point': True, 'field_failure_can_leave_partial_coordinates': True,
            'arithmetic_storage': selected_blinding_storage(client, source, evidence),
            'caller': selected_blinding_caller(client, source, evidence)}


def selected_point_multiplication(client, source, evidence):
    point, affine, wide = (evidence[p] for p in (P384_POINT_MUL, P384_AFFINE, P384_WIDE))
    parents = (P384_PRODUCTS, P384_WIDE, P384_AFFINE)
    callback = point['callback']
    if ((point['client_sha256'], point['source_revision']) != (client, source)
            or point['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or [callback[k] for k in ('u1_product_call', 'u2_product_call')] != wide['source_modular_product_call_sites']
            or point['group_method'] != affine['ec_method'] or callback['point_mul_call'] != '0x3cbc84'
            or callback['affine_x_call'] != '0x3cbca0' or point['multiply_slot_value'] != 0
            or any(point['routine_sha256'][k] != affine['routine_sha256'][k]
                   for k in ('EC_POINT_get_affine_coordinates', 'ossl_ecdsa_simple_verify_sig'))):
        raise ValueError('point multiplication selects a different group, scalar source or coordinate callback')
    rows = point['recoding_rows']
    tables = {f'{q},{g}': [2**(q-1), 2**(g-1)] for q in range(1, 5) for g in range(1, 5)}
    if ([(r['index'], r['point'], r['scalar'], r['destination']) for r in rows]
            != [(0, 'public Q', 'u2', 'lengths[0]'), (1, 'generator G', 'u1', 'lengths[1]')]
            or any((r['bit_length_call'], r['recoder_call']) != ('0x3c9218', '0x3c9298') for r in rows)
            or {k: row['table_sizes'] for k, row in point['table_setups'].items()} != tables
            or set(point['letters']) != {0, *range(-15, 16, 2)}
            or not {'P384_WNAF_FROM_INFINITY', 'P384_WNAF_PAD_DIGIT', 'P384_WNAF_TWO_ROW_HORNER'}.issubset(
                point['closed_induction']['closed'])):
        raise ValueError('point multiplication selects a different signed digit, scalar row or table')
    return {'expression': 'u1*G + u2*Q', 'point_mul_call': callback['point_mul_call'],
            'affine_x_call': callback['affine_x_call'], 'digit_fold': 'P384_WNAF_TWO_ROW_HORNER',
            'signed_digit_recoding': selected_signed_digits(client, evidence),
            'field_addition': selected_field_addition(client, source, evidence),
            'field_subtraction': selected_field_subtraction(client, source, evidence),
            'point_methods': selected_point_methods(client, source, evidence),
            'batch_normalization': selected_batch_affine(client, source, evidence),
            'coordinate_blinding': selected_coordinate_blinding(client, source, evidence)}


def selected_signature_helpers(client, source, evidence):
    order, inverse, products = (evidence[p] for p in (P384_ORDER, P384_INVERSE, P384_PRODUCTS))
    scalar, remainder = evidence[P384_SCALARS], evidence[P384_REMAINDER]
    if ((inverse['client_sha256'], inverse['source_revision']) != (client, source)
            or inverse['predecessors_sha256'] != {p: RECEIPTS[p] for p in (P384_IMPORT, P384_ORDER)}
            or inverse['inputs_sha256'][P384_SCALARS] != RECEIPTS[P384_SCALARS]
            or inverse['order_hex'] != order['selected_order_hex'] or inverse['callback_paths'] != scalar['symbolic_callback_paths']
            or int(inverse['exponent_hex'], 16) + 2 != int(order['selected_order_hex'], 16)
            or inverse['closed_hol_theorem'] != 'P384_FERMAT_INVERSE' or inverse['machine']['window_bits'] != 5):
        raise ValueError('scalar inversion selects a different group order or exponent')
    if ((products['client_sha256'], products['source_revision']) != (client, source)
            or products['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_SCALARS, P384_REMAINDER)}
            or products['callback_modular_product_calls'] != ['0x3cbc38', '0x3cbc54']
            or products['exact_product_limb_limit'] != 12 or products['width_and_alias_routes'] != 98
            or products['linked_symbols']['BN_div'] != remainder['linked_symbol_bytes']['BN_div']
            or products['solver_sha256'] != remainder['solver_sha256']):
        raise ValueError('scalar products select a different operand, division helper or width')
    wide, affine = evidence[P384_WIDE], evidence[P384_AFFINE]
    limit = 64 * products['exact_product_limb_limit']
    if ((wide['client_sha256'], wide['source_revision']) != (client, source)
            or wide['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_PRODUCTS, P384_REMAINDER)}
            or wide['public_input_limit_exclusive'] != 2**limit or wide['input_limb_counts'] != list(range(13))
            or wide['quotient_window_counts'] != [max(1, n-5) for n in range(13)]
            or wide['verified_estimate_frame_and_spill_entries'] != sum(wide['quotient_window_counts'])
            or wide['estimate_paths_by_window_offset'] != [7] * 7 or wide['callback_product_specialization_checks'] != 2
            or wide['division_abi'] != products['division_abi']
            or wide['source_modular_product_call_sites'] != products['callback_modular_product_calls']
            or any(wide['linked_symbols'][k] != products['linked_symbols'][k] for k in ('BN_div', 'bn_div_fixed_top', 'bn_mul_words'))):
        raise ValueError('wide order reduction does not cover both scalar product calls')
    paths = affine['native_paths']
    if ((affine['client_sha256'], affine['revision']) != (client, source)
            or affine['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_ORDER, P384_SCALARS, P384_DISPATCH)}
            or affine['ec_method'] != inverse['group_method']
            or affine['arithmetic']['field_prime_hex'] != f'{2**384 - 2**128 - 2**96 + 2**32 - 1:096x}'
            or 'P384_PROJECTIVE_X' not in affine['arithmetic']['closed_theorems']
            or any(paths[k]['callback_cut'] != remainder['linked_symbol_bytes']['BN_nnmod'][0] or paths[k]['return_value'] != 1
                   for k in ('unit_z', 'general_z', 'general_multilimb_z')) or paths['infinity']['return_value'] != 0):
        raise ValueError('affine extraction selects a different field, result or callback destination')
    return {'order_inverse_exponent_hex': inverse['exponent_hex'], 'order_inverse_exponentiation': inverse['exponentiation_call'],
            'ordinary_product_bits': limit, 'reduction_covers_full_product': True,
            'affine_x_theorem': 'P384_PROJECTIVE_X', 'inverse_schedule': selected_inverse_schedule(client, source, evidence),
            'montgomery_product': selected_montgomery_product(client, source, evidence),
            'point_multiplication': selected_point_multiplication(client, source, evidence),
            'proof_sha256': {p: RECEIPTS[p] for p in (P384_INVERSE, P384_PRODUCTS, P384_WIDE, P384_AFFINE,
                                                      P384_WINDOW, P384_MONT_PRODUCT, P384_WNAF, P384_POINT_MUL)}}


def selected_signature_hash(client, evidence):
    evp, numerical, cose = (evidence[p] for p in (RUST_EVP, SHA384, COSE_SIGNATURE))
    historical = cose['single_process_immutable_aws']
    exports = ('CLIENT_SHA384_INIT_MESSAGE_CONTEXT', 'CLIENT_SHA384_UPDATE_ONE_MESSAGE', 'CLIENT_SHA384_FINAL_MESSAGE_DIGEST')
    if (evp['elf_sha256'] != client or any(evp['parents_sha256'][p] != RECEIPTS[p] for p in (SHA384, COSE_SIGNATURE))
            or evp['closed_numerical_theorems_sha256'] != {x: numerical['closed_theorem_sha256'][x] for x in exports}
            or evp['archive']['source_aws_document_sha256'] != historical['document_sha256']
            or evp['archive']['canonical_signed_bytes_sha256'] != historical['sig_structure_sha256']
            or evp['archive']['cases'][str(historical['original_sig_structure_bytes'])]['sha384'] != historical['digest_passed_to_p384']):
        raise ValueError('Rust EVP evidence selects a different SHA-384 implementation or input')
    paths = evp['original_instructions_and_obligations']
    for name, expected in [('empty', ['init', 'final']), ('nonempty', ['init', 'update', 'final'])]:
        if paths[name]['digest_bytes_checked'] != 48 or [step for step, _ in paths[name]['numerical_calls']] != expected:
            raise ValueError('Rust EVP path omits a numerical digest operation')
    return {'proof_sha256': RECEIPTS[RUST_EVP], 'numerical_theorems_sha256': evp['closed_numerical_theorems_sha256'],
            'digest_bytes': 48}


def selected_signing_capacity(monitor, evidence):
    bound = evidence[SIGNING_CAPACITY_BOUND]
    pattern = evidence[SIGNING_REGISTRY_PATTERN]
    census = bound['census']
    event = bound['interface']
    staged_monitor = 'incremental_signing_monitor.rs'
    pattern_proof = 'proof/signing-registry-pattern/advantage.rs'
    if (bound['parents_sha256'] != {p: RECEIPTS[p] for p in (SIGNING_REGISTRY_PATTERN, INCREMENTAL_SIGNING_MONITOR)}
            or bound['tools_sha256'] != monitor['tools_sha256'] or bound['tools_sha256'] != pattern['tools_sha256']
            or bound['staged_modules_sha256'][staged_monitor] != monitor['staged_modules_sha256'][staged_monitor]
            or bound['inputs_sha256'][pattern_proof] != pattern['inputs_sha256'][pattern_proof]
            or event['collector'] != 'signing_capture::collect' or event['driver'] != monitor['interface']['adaptive_driver']
            or event['event'] != monitor['registry_observation']['type'] or event['loss'] != pattern['projected_event']
            or census['source_weight'] != pattern['observer'] + '.total' or census['game_weight'] != 'finite_oracle::weight(game)'
            or census['decisions'] != ['Decision::Alarm', 'Decision::Clear', 'Decision::Unknown']
            or census['stops'] != ['End::Capacity', 'End::Limit', 'End::SourceEnd']
            or census['charge'] != 'witnessed + unresolved, once per tape'
            or census['clear'] != 'SourceEnd, no witnessed alarm, same complete source trace'
            or census['missing_record_or_mismatched_prefix'] != 'unresolved'
            or not {'partition', 'source_bound', 'game_bound'}.issubset(bound['theorems'])):
        raise ValueError('signing capacity bound selects a different driver, population or alarm')
    return {'proof_sha256': RECEIPTS[SIGNING_CAPACITY_BOUND], 'entry': event['collector'],
            'unknown_runs_charged_once': True, 'source_total': census['source_weight'], 'game_total': census['game_weight']}


def selected_incremental_monitor(advantage, evidence):
    record = evidence[INCREMENTAL_SIGNING_MONITOR]
    article = 'proof/receipt-owner-advantage/registry_law.rs'
    if (record['parents_sha256'] != {RECEIPT_OWNER_ADVANTAGE: RECEIPTS[RECEIPT_OWNER_ADVANTAGE]}
            or record['tools_sha256'] != advantage['tools_sha256']
            or record['inputs_sha256'][article] != advantage['inputs_sha256'][article]
            or record['interface']['event_step'] != 'incremental_signing_monitor::Monitor::step'
            or record['registry_observation']['prefix_state'] != 'receipt_registry_law::monitored'
            or record['registry_observation']['loss'] != 'receipt_registry_law::loses'
            or record['capacity']['outcome'] != 'Outcome::Capacity'
            or record['feedback']['verify'] != 'Some(actual verifier answer)' or record['feedback']['enroll_or_sign'] != 'None'):
        raise ValueError('incremental signing monitor selects a different prefix, answer or capacity outcome')
    return {'proof_sha256': RECEIPTS[INCREMENTAL_SIGNING_MONITOR], 'entry': record['interface']['event_step'],
            'terminal_overflow_preserves_last_admitted_prefix': True, 'pull_feedback_is_last_answer_or_none': True,
            'capacity_bound': selected_signing_capacity(record, evidence)}


def selected_registry_pattern(advantage, evidence):
    result = evidence[SIGNING_REGISTRY_PATTERN]
    if (result['parents_sha256'] != {p: RECEIPTS[p] for p in (RECEIPT_OWNER_ADVANTAGE, ISSUANCE_COUPLING)}
            or result['tools_sha256'] != advantage['tools_sha256']
            or result['observer'] != advantage['adaptive_observer']
            or result['projected_event'] != 'receipt_registry_law::loses'
            or result['inputs_sha256']['proof/receipt-owner-advantage/registry_law.rs'] !=
               advantage['inputs_sha256']['proof/receipt-owner-advantage/registry_law.rs']
            or result['observed_fields'] != ['operation order', 'signer equality', 'signed input equality',
                                             'signed input length', 'signature length', 'verification result']
            or set(result['theorems']) != {'prefix', 'preserves_missing', 'application', 'contraction',
                                           'partial_application', 'distinct_roots'}
            or result['requires_faithful_online_game_realization'] is not True or result['allows_different_key_types'] is not True):
        raise ValueError('signing registry comparison selects a different event, projection or observer')
    return {'proof_sha256': RECEIPTS[SIGNING_REGISTRY_PATTERN], 'preserves_missing_on_every_prefix': True,
            'ordered_pattern_discrepancy_required': True, 'supports_certified_partial_counts': True}


def selected_receipt_owner(caller, evidence):
    record = evidence[RECEIPT_OWNER_SIGNING]
    registry = evidence[OFFER_SIGNING_REDUCTION]
    parents = (APPROVAL_QUERY_ORIGIN, OFFER_SIGNING_REDUCTION)
    article = 'proof/client-approval-query-origin/origin.rs'
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or record['inputs_sha256'][article] != caller['inputs_sha256'][article]
            or record['run_wide_registry_event'] != registry['registry']['query']
            or (record['approval_theorem'], record['ownership_event']) != ('owner_from_approval', 'receipt_gate::good_owner')
            or any(record[k] is not True for k in ('receipt_cut_and_whole_execution', 'epoch_must_precede_signing',
                                                   'requires_faithful_enrollment_epochs_signing_and_query_order'))):
        raise ValueError('receipt ownership selects a different signing time, source call or registry')
    advantage = evidence[RECEIPT_OWNER_ADVANTAGE]
    if (advantage['parents_sha256'] != {p: RECEIPTS[p] for p in (RECEIPT_OWNER_SIGNING, CERTIFIED_SIGNING_GAME)}
            or advantage['per_approval'] != 'receipt_owner_signing::' + record['approval_theorem']
            or advantage['registry_game'] != 'registry: ' + record['run_wide_registry_event']
            or (advantage['adaptive_observer'], advantage['adaptive_theorem'], advantage['registry_theorem']) !=
               ('binding_experiment::score', 'adaptive_owner_bound', 'independent_registry_bound')
            or advantage['source_registry_online_adapter_required'] is not True):
        raise ValueError('adaptive receipt bound selects a different observer, ownership proof or signing game')
    return {'proof_sha256': RECEIPTS[RECEIPT_OWNER_SIGNING], 'theorem': record['approval_theorem'],
            'requires_epoch_at_signing': True, 'requires_ordered_monitor': True,
            'adaptive_bound': {'proof_sha256': RECEIPTS[RECEIPT_OWNER_ADVANTAGE],
                               'registry_event_charged_once_per_run': True, 'external_registry_law_discrepancy_included': True,
                               'equality_pattern': selected_registry_pattern(advantage, evidence),
                               'incremental_monitor': selected_incremental_monitor(advantage, evidence)}}


def selected_monitored_callback(online, evidence):
    result = evidence[MONITORED_SIGNING_CALLBACK]
    monitor = evidence[INCREMENTAL_SIGNING_MONITOR]
    identity = evidence[SIGNING_KEY_IDENTITY]
    parents = (ONLINE_SIGNING_ADAPTER, INCREMENTAL_SIGNING_MONITOR, SIGNING_KEY_IDENTITY)
    if (result['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or result['tools_sha256'] != online['tools_sha256']
            or result['staged_modules_sha256']['incremental_signing_monitor.rs'] !=
               monitor['inputs_sha256']['proof/incremental-signing-monitor/monitor.rs']
            or result['staged_modules_sha256']['signing_key_identity.rs'] !=
               identity['inputs_sha256']['proof/signing-key-identity/signing_key_identity.rs']
            or result['staged_modules_sha256']['field.rs'] != identity['inputs_sha256']['proof/signing-key-identity/field.rs']
            or result['source_entries'] != ['client::approve_monitored', 'offer_qualification::verify_decoded_monitored']
            or result['normalizer'] != 'signing_key_identity::Keys'
            or set(result['occurrence_theorems']) != {'reached','increasing','unique','client_position'}
            or result['archive']['archive_calls'] != online['archive']['archive_calls']
            or result['archive']['audit'] != [False, True, None]
            or result['authenticated_external_signing_history'] is not False
            or result['host_fixture_is_selected_arm64_execution'] is not False):
        raise ValueError('monitored signing callback selects a different norm, history, answer or source entry')
    return {'proof_sha256': RECEIPTS[MONITORED_SIGNING_CALLBACK], 'source_entry': result['source_entries'][0],
            'orders_completed_checks_by_occurrence': True, 'requires_authentic_enrollments_and_issuance': True}


def selected_online_signing(caller, evidence):
    record = evidence[ONLINE_SIGNING_ADAPTER]
    parents = (APPROVAL_QUERY_ORIGIN, CLIENT_CERTIFICATES, COSE_SIGNATURE)
    calls = record['archive']['archive_calls']
    certs = evidence[CLIENT_CERTIFICATES]['archive']['cpus']['max']['links']
    cose = evidence[COSE_SIGNATURE]['single_process_immutable_aws']
    expected = [(r['child_tbs_sha256'], r['tbs_bytes'], r['raw_signature_sha256']) for r in certs]
    expected.append((cose['sig_structure_sha256'], cose['original_sig_structure_bytes'], cose['verified_signature_sha256']))
    if ([(r['message'], r['bytes'], r['signature']) for r in calls] != expected or len(calls) != 5
            or any(r['answer'] is not True for r in calls)
            or record['archive']['service_profile_submissions'] != 0 or record['archive']['scalar_filter_submissions'] != 0
            or record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or record['selected_parent_client_sha256'] != caller['client_sha256']
            or record['tools_sha256'] != caller['tools_sha256']
            or record['source_entry'] != 'client::approve_online'
            or record['callback_arguments'] != ['normalized public key', 'original preimage', '96-byte signature']
            or record['source_budget_calls'] != [16,17] or record['message_limits_bytes'] != [1024,16297]
            or record['charges_outstanding_request'] is not True or record['full_caller_requires_alignment'] is not True
            or record['pointwise_equivalence_requires_global_alignment'] is not False
            or record['historical_archive_is_a_service_approval'] is not False
            or record['host_replay_is_selected_arm64_execution'] is not False):
        raise ValueError('online signing adapter selects a different client, callback or reply contract')
    return {'proof_sha256': RECEIPTS[ONLINE_SIGNING_ADAPTER], 'entry': record['source_entry'],
            'charges_inflight_check': True, 'full_caller_requires_aligned_oracle_replies': True,
            'monitored_callback': selected_monitored_callback(record, evidence)}


def selected_approval_query_origin(queries, evidence):
    record = evidence[APPROVAL_QUERY_ORIGIN]
    parents = (OFFER_VERIFY_QUERIES, HISTORICAL_OFFER)
    functions = {'attestation_acceptance::verify_observed', 'nitro_client::verify_claims_at',
                 'nitro_client::verify_claims', 'nitro_client::verify_evidence', 'client::approve',
                 'offer_qualification::verify_decoded'}
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or record['client_sha256'] != queries['client_sha256'] or record['tools_sha256'] != queries['tools_sha256']
            or (record['source_entry'], record['qualified_entry'], record['evidence_offset']) !=
                ('client::approve_observed', 'offer_qualification::verify_decoded_observed', 176)
            or not functions.issubset(record['executable_erasure_sha256'])
            or any(record[k] is not True for k in ('pinned_root_for_qualified_entry', 'observes_one_successful_invocation',
                   'reuses_actual_verifier_result', 'same_document_for_approved_claims_and_queries',
                   'qualified_entry_starts_after_policy_decoding'))):
        raise ValueError('client approval query origin selects a different caller, verifier or receipt')
    return {'proof_sha256': RECEIPTS[APPROVAL_QUERY_ORIGIN], 'source_entry': record['source_entry'],
            'qualified_entry': record['qualified_entry'], 'same_document_for_claims_and_queries': True,
            'online_signing': selected_online_signing(record, evidence),
            'receipt_owner': selected_receipt_owner(record, evidence)}


def selected_signing_budget(evidence):
    record = evidence[SIGNING_REGISTRY_BUDGET]
    game = evidence[CERTIFIED_SIGNING_GAME]['games']['registry']
    source = evidence[OFFER_VERIFY_QUERIES]
    parents = (CERTIFIED_SIGNING_GAME, OFFER_VERIFY_QUERIES, OFFER_VERIFY_BUDGET, OFFER_SIGNING_REDUCTION, RECEIPT_OWNER_ADVANTAGE)
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or record['registry_model_sha256'] != game['model_sha256']
            or record['registry_transcript_sha256'] != game['transcript_sha256']
            or record['restored_verifier_query_bounds_sha256'] != source['staged_modules_sha256']['verifier_query_bounds']
            or set(record['positive']['runtime_upper']) != set(game['time_definitions'])):
        raise ValueError('signing budget selects a different game, resource proof or reduction time')
    return {'proof_sha256': RECEIPTS[SIGNING_REGISTRY_BUDGET], 'game_query': game['query'],
            'requires_operation_prices_and_primitive_bounds': True, 'reference_check_signature_bytes': 96}


def selected_verifier_query_projection(budget, evidence):
    record = evidence[OFFER_VERIFY_QUERIES]
    parents = (HISTORICAL_OFFER, OFFER_SIGNING_HISTORY, OFFER_SIGNING_REDUCTION, OFFER_VERIFY_BUDGET)
    functions = {'p384_signature::verify', 'attestation_path::verify_link', 'attestation_path::verify',
                 'attestation_acceptance::signing_digest', 'attestation_acceptance::authenticate_signature',
                 'attestation_acceptance::verify'}
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or record['source_entry'] != 'attestation_acceptance::verify_observed'
            or set(record['production_erasure_sha256']) != functions
            or any(record['inputs_sha256']['tee/boundary/src/' + module] != evidence[HISTORICAL_OFFER]['production_boundary_sha256'][module]
                   for module in ('attestation_acceptance.rs', 'attestation_path.rs', 'p384_signature.rs'))
            or not {'prefix_cost', 'registry_step', 'successful_history', 'interleaved_source_budget'}.issubset(record['theorems'])
            or record['staged_modules_sha256']['offer_query_budget'] != budget['inputs_sha256']['proof/offer-verifier-budget/budget.rs']
            or [record['max_certificate_calls'], record['max_cose_calls']] != budget['max_certificate_and_report_checks']
            or record['max_calls_per_attempt'] != budget['maximum_checks_per_started_attempt']
            or record['max_raw_bytes_per_attempt'] != budget['maximum_signed_input_bytes_per_attempt']
            or record['max_certificate_message_bytes'] != budget['maximum_certificate_input_bytes']
            or record['max_cose_message_bytes'] != budget['maximum_cose_input_bytes']
            or record['requires_faithful_interleaving_of_returning_source_prefixes'] is not True
            or record['covers_rejected_returns'] is not True or record['counts_returned_primitive_calls'] is not True):
        raise ValueError('verifier query projection selects a different source, dispatch site or completion scope')
    return {'proof_sha256': RECEIPTS[OFFER_VERIFY_QUERIES], 'entry': record['source_entry'],
            'scope': 'Exact signed inputs and Boolean results on completed source calls, including rejected returns.',
            'rejected_returns_included': True, 'approval_origin': selected_approval_query_origin(record, evidence)}


def selected_offer_signing_history(client, evidence):
    record = evidence[OFFER_SIGNING_HISTORY]
    links = evidence[CLIENT_CERTIFICATES]
    offer = evidence[HISTORICAL_OFFER]
    parents = (CLIENT_CERTIFICATES, COSE_SIGNATURE, P384_WIRE_EQUATION, HISTORICAL_OFFER, RUST_EVP)
    if (record['client_sha256'] != client or record['root_sha256'] != links['archive']['root_sha256']
            or record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or record['tools_sha256'] != offer['tools_sha256']
            or record['native_conditional_interface'] not in evidence[P384_WIRE_EQUATION]['closed']
            or (record['theorem'], record['from_issuance'], record['derived_subject_key'],
                record['native_conditional_interface']) !=
               ('approved_offer_origin', 'path_from_issuance', 'signed_subject', 'RAW_ES384_ACCEPTS_IFF')
            or record['signature_checks_including_cose'] != [2, 17]
            or record['certificate_and_cose_initial_octets'] != [48, 132]
            or record['issuer_log_before_decision_required'] is not True
            or record['monitored_key_provisioning_required'] is not True
            or record['establishes_cryptographic_advantage'] is not False):
        raise ValueError('offer signing history selects a different certificate path, signer or issuance contract')
    reduction = evidence[OFFER_SIGNING_REDUCTION]
    games = evidence[CERTIFIED_SIGNING_GAME]['games']
    registry = games['registry']
    if (reduction['client_sha256'] != client or reduction['source_theorem'] != record['theorem']
            or reduction['parents_sha256'] != {k: RECEIPTS[k] for k in (OFFER_SIGNING_HISTORY, CERTIFIED_SIGNING_GAME)}
            or set(reduction['theorems']) != {'approved_offer_registry', 'causal', 'table_correspondence'}
            or reduction['requires_accurate_ordered_online_embedding'] is not True
            or reduction['requires_consistent_key_identity_and_enrollment'] is not True
            or reduction['registry'] != registry or registry['query'] != 'event(missing_signed_input) ==> false'
            or set(registry['time_definitions']) != {'time_1', 'time_2', 'time_3'}
            or games['replay']['normalized_true'] != ['enrollment', 'initial', 'replayed'] or games['replay']['bound'] != '0'):
        raise ValueError('offer signing reduction selects a different registry, event, time bound or enrollment requirement')
    budget = evidence[OFFER_VERIFY_BUDGET]
    cert_calls, report_calls = budget['max_certificate_and_report_checks']
    if (budget['client_sha256'] != client or budget['parents_sha256'] != {OFFER_SIGNING_REDUCTION: RECEIPTS[OFFER_SIGNING_REDUCTION]}
            or budget['theorem'] != 'query_budget' or (cert_calls, report_calls) != (16, 1)
            or budget['maximum_checks_per_started_attempt'] != cert_calls + report_calls
            or budget['maximum_checks_per_started_attempt'] != record['signature_checks_including_cose'][1]
            or budget['minimum_cose_envelope_overhead_bytes'] != 87
            or budget['maximum_cose_input_bytes'] != 16384 - budget['minimum_cose_envelope_overhead_bytes']
            or budget['maximum_certificate_input_bytes'] != 1024
            or budget['maximum_signed_input_bytes_per_attempt'] != cert_calls * budget['maximum_certificate_input_bytes']
                + report_calls * budget['maximum_cose_input_bytes']
            or budget['includes_inflight_and_rejected_attempts'] is not True or budget['deployment_call_trace_and_costs_verified'] is not False):
        raise ValueError('verifier query budget selects a different call count, input size or scope')
    return {'proof_sha256': RECEIPTS[OFFER_SIGNING_HISTORY], 'root_sha256': record['root_sha256'],
            'theorem': record['theorem'], 'subject_key_from_signed_certificate': record['derived_subject_key'],
            'signature_checks_including_cose': record['signature_checks_including_cose'],
            'requires_issuer_history_and_monitored_provisioning': True,
            'signing_game': {'proof_sha256': RECEIPTS[CERTIFIED_SIGNING_GAME], 'reduction_sha256': RECEIPTS[OFFER_SIGNING_REDUCTION],
                             'query': registry['query'], 'bound': registry['bound'], 'reduction_times': registry['time_definitions'],
                             'resource_calculator': selected_signing_budget(evidence),
                             'source_query_projection': selected_verifier_query_projection(budget, evidence),
                             'verifier_query_budget': {'proof_sha256': RECEIPTS[OFFER_VERIFY_BUDGET],
                                 'calls_per_started_attempt': cert_calls + report_calls, 'max_input_bytes': budget['maximum_cose_input_bytes'],
                                 'sum_input_bytes_per_started_attempt': budget['maximum_signed_input_bytes_per_attempt']},
                             'requires_accurate_ordered_online_embedding': True}}


def selected_certificate_links(client, evidence):
    links = evidence[CLIENT_CERTIFICATES]
    sample = evidence[COSE_SIGNATURE]['single_process_immutable_aws']
    archive = links['archive']
    expected = (COSE_SIGNATURE, P384_CALLER_WIDTH, P384_VERDICT)
    if (links['client_sha256'] != client or archive['client_sha256'] != client
            or links['parents_sha256'] != {p: RECEIPTS[p] for p in expected}
            or links['linked_code_sha256']['0x38f3ec'] != sample['linked_symbols']['verify_signature']['sha256']
            or links['linked_code_sha256']['0x38f7fc'] != sample['linked_symbols']['hash384']['sha256']
            or archive['document_sha256'] != sample['document_sha256']
            or archive['root_sha256'] != sample['embedded_trust_root_and_first_bundle_der_sha256']
            or archive['historical_unix_seconds'] != sample['path_verification_unix_seconds']
            or archive['archive_output_sha256'] != sample['complete_public_output_sha256']
            or set(archive['cpus']) != set(sample['complete_public_output_sha256'])):
        raise ValueError('certificate links select a different document, trust root or verifier')
    for cpu in archive['cpus'].values():
        edges = cpu['links']
        if (len(edges) != sample['bundle_certificates_including_root'] or cpu['root_self_signature_calls'] != 0
                or edges[0]['parent_der_sha256'] != archive['root_sha256']
                or any(a['child_der_sha256'] != b['parent_der_sha256'] for a, b in zip(edges, edges[1:]))
                or any(edge['link_return'] != 1 or edge['verifier_return'] != 1 for edge in edges)
                or cpu['returned_leaf_point_sha256'] != sample['verified_leaf_point_sha256']
                or cpu['cose'] != {'digest_sha384': sample['digest_passed_to_p384'],
                                  'signature_sha256': sample['verified_signature_sha256'], 'verifier_return': 1}):
            raise ValueError('certificate chain selects a different parent, child or COSE signing leaf')
    return {'proof_sha256': RECEIPTS[CLIENT_CERTIFICATES], 'native_link_paths': len(links['symbolic']['link_paths']),
            'source_maximum_ca_certificates': 16, 'historical_verified_links': sample['bundle_certificates_including_root']}


def selected_sqrt_power(client, source, evidence):
    power, caller = evidence[P384_SQRT_POWER], evidence[P384_COMPRESSED]
    field = caller['field_interface']
    parents = (P384_COMPRESSED, P384_SET_AFFINE, P384_FIELD_INVERSION, P384_MONT_CONTEXT,
               P384_MONT_PRODUCT, P384_MONT_SHORT, P384_MONT_ENCODE, P384_MONT_DECODE,
               P384_WIDE, P384_PRODUCTS, P384_WINDOW)
    scope = power['scope']
    exponent = int(field['root_exponent'], 16)
    if ((power['client_sha256'], power['source_revision']) != (client, source)
            or power['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or (power['call'], power['field_prime'], power['sqrt_exponent'])
            != (field['root_mod_exp_call'], field['prime'], hex(exponent))
            or any(power['linked_symbols'][x] != caller['linked_symbols'][x] for x in ('BN_mod_sqrt', 'BN_mod_exp'))
            or scope['reached_base_min'] != 2 or int(scope['reached_base_max'], 16) != int(field['prime'], 16) - 1
            or scope['normalized_input_widths'] != list(range(1, 7)) or scope['concludes_modular_power'] is not True
            or scope['zero_one_shortcuts_in_parent'] is not True or scope['pooled_base_exponent_ct_bits_clear'] is not True
            or scope['ordinary_selected_field_context_required'] is not True
            or not set(power['verified_hol_interfaces']).issubset(evidence[P384_FIELD_INVERSION]['field_hol_theorems'])
            or not {'FIELD_POWER_BOUND', 'FIELD_POWER_STEP', 'FIELD_POWER_DECODE'}.issubset(power['verified_hol_interfaces'])
            or scope['successful_storage_and_helper_framing_required'] is not True
            or power['field_context_origin']['fresh_context'] != evidence[P384_MONT_CONTEXT]['contexts']['field']):
        raise ValueError('square-root power selects a different native call, field, exponent or operand contract')
    fixed = power['fixed_window']
    regular = power['mont_dispatch_and_sliding_window']['scans']['ordinary']
    rows = power['word_intervals']
    if (regular['products'] != 452 or regular['final_exponent'] != hex(exponent)
            or fixed['products'] != 486 or fixed['alignments'] != [0, 16, 32, 48]
            or any(d < 0 or d > 31 for d in fixed['digits'])
            or sum(d << (5 * i) for i, d in enumerate(reversed(fixed['digits']))) != exponent
            or len(rows) != 27 or rows[0]['low'] != 2 or rows[-1]['high'] != 2**64 - 1
            or any(a['high'] + 1 != b['low'] for a, b in zip(rows, rows[1:]))
            or any(r['low'] > r['high'] or r['bits'] != exponent.bit_length() - 1 for r in rows)
            or power['seven_word_field_spill']['field_division_windows']['7'] != 2):
        raise ValueError('square-root power misses a native scan, limb width or word-interval case')
    return {'proof_sha256': RECEIPTS[P384_SQRT_POWER], 'exponent': hex(exponent),
            'word_intervals': len(rows), 'sliding_products': regular['products'], 'fixed_products': fixed['products'],
            'requires_successful_native_storage_and_montgomery_context': True}


def selected_key_coordinates(client, source, evidence, encodings):
    math, compressed, affine = (evidence[p] for p in (P384_SEC1, P384_COMPRESSED, P384_SET_AFFINE))
    parent_sets = (
        (math, (CLIENT_CERTIFICATES, P384_CALLER_WIDTH, P384_EQUATION, P384_VERDICT, P384_DISPATCH)),
        (compressed, (P384_FIELD_ADD, P384_FIELD_HALF, P384_FIELD_SHIFT, P384_FIELD_SUB,
                      P384_MONT_CONTEXT, P384_MONT_DECODE, P384_SEC1)),
        (affine, (P384_FIELD_ADD, P384_MONT_CONTEXT, P384_MONT_DECODE, P384_MONT_ENCODE,
                  P384_MONT_PRODUCT, P384_MONT_SHORT, P384_POINT_BLIND, P384_REMAINDER, P384_SCALARS)))
    if any((r['client_sha256'], r['source_revision']) != (client, source)
           or r['parents_sha256'] != {p: RECEIPTS[p] for p in parents} for r, parents in parent_sets):
        raise ValueError('coordinate reconstruction selects different client or predecessor proofs')
    curve = math['hol']
    prime = evidence[P384_KEY_FILTER]['field_prime']['big_endian']
    if (math['named_curve'] != evidence[P384_DISPATCH]['nid'] or math['field_prime_hex'] != prime
            or math['form_lengths'] != sorted(map(int, encodings))
            or math['coordinate_bytes'] != 48 or math['compressed_tags'] != encodings['49']
            or [math['uncompressed_tag']] != encodings['97'] or curve['stock_group'] != 'p384_group'
            or curve['stock_sources_sha256'] != evidence[P384_EQUATION]['hol']['stock_curve_files_sha256']
            or not {'SEC1_DECODE_RELATION', 'SEC1_RAW_UNIQUE', 'SEC1_ALL_FINITE_ROUNDTRIP'}.issubset(curve['closed'])):
        raise ValueError('SEC 1 decoding theorem differs from the application encoding or curve')
    archived = math['public']['archived_points']
    paths = evidence[CLIENT_CERTIFICATES]['archive']['cpus']['max']
    expected_keys = {r['parent']: r['parent_key_sha256'] for r in paths['links']}
    expected_keys[paths['links'][-1]['child']] = paths['returned_leaf_point_sha256']
    if {name: row['uncompressed_sha256'] for name, row in archived.items()} != expected_keys:
        raise ValueError('SEC 1 historical points select a different certificate or COSE signer')

    entries = evidence[P384_KEY_OCTETS]['native_entries']
    field = compressed['field_interface']
    matched = set(compressed['matched_sec1_theorems'])
    scope = compressed['scope']
    if (compressed['sec1_hol_article_sha256'] != curve['article_sha256']
            or not {'SEC1_SQRT_GUARD', 'SEC1_NATIVE_SELECTED_Y', 'SEC1_EXPAND'}.issubset(matched)
            or not matched.issubset(curve['closed'])
            or field['root_exponent'] != '0x' + math['sqrt_exponent_hex']
            or field['prime'] != '0x' + prime or field['b'] != '0x' + math['curve_b_hex']
            or field['rhs_coefficients_low_to_high'] != [field['b'], hex(int(prime, 16) - 3), '0x0', '0x1']
            or scope['parity_bits'] != [0, 1] or scope['native_operand_square_check'] is not True
            or scope['ordinary_field_power_is_conditional'] is not True
            or scope['ordinary_field_mul_square_and_remainder_are_conditional'] is not True):
        raise ValueError('compressed signer key selects a different square root, parity or field contract')
    for name in ('EC_POINT_set_compressed_coordinates', 'EC_POINT_set_affine_coordinates'):
        if any(compressed['linked_symbols'][name][k] != value for k, value in entries[name].items()):
            raise ValueError('compressed signer key uses a different native coordinate routine')
    modulus = int(prime, 16)
    stored = evidence[P384_MONT_CONTEXT]['group_fields']
    for slot, coefficient in (('a_montgomery_hex', -3), ('b_montgomery_hex', int(math['curve_b_hex'], 16)),
                              ('one_montgomery_hex', 1)):
        if int(stored[slot], 16) != (coefficient << 384) % modulus:
            raise ValueError('stored affine curve coefficients differ from the SEC 1 curve')
    setter = entries['EC_POINT_set_affine_coordinates']
    if (affine['linked_symbols']['EC_POINT_set_affine_coordinates'] != [setter[k] for k in ('pc', 'bytes', 'sha256')]
            or affine['field_reduction']['modulus'] != prime or affine['setter_entry'] != setter['pc']
            or affine['decoded_program']['coordinates'] != ['x', 'y', 'one'] or affine['decoded_program']['unit_flag'] != 1
            or affine['curve_comparison_return'] != {str(i): int(i == 0) for i in range(-6, 7)}
            or not {'SETTER_DECODED_GATE', 'SETTER_UNIT_PROJECTION', 'SETTER_SELECTED_P384'}.issubset(affine['hol']['closed'])):
        raise ValueError('affine signer key installation differs from the standard curve or stored coordinates')
    return {'proof_sha256': {p: RECEIPTS[p] for p in (P384_SEC1, P384_COMPRESSED, P384_SET_AFFINE)},
            'curve_group': curve['stock_group'], 'unique_finite_decoded_point_theorem': 'SEC1_RAW_UNIQUE',
            'affine_setter_entry': setter['pc'], 'requires_ordinary_modular_arithmetic_and_storage': True,
            'square_root_power': selected_sqrt_power(client, source, evidence)}


def selected_key_validation(client, source, evidence):
    check = evidence[P384_KEY_CHECK]
    machine, math = check['machine'], check['mathematics']
    caller = machine['joined_caller']
    clone = evidence[P384_KEY_COPY]
    setter = evidence[P384_SET_AFFINE]['decoded_program']
    parents = (P384_KEY_COPY, P384_SET_AFFINE, P384_AFFINE, P384_POINT_BLIND, P384_SEC1, P384_MONT_DECODE, P384_MONT_CONTEXT)
    if ((check['client_sha256'], check['source_revision']) != (client, source)
            or check['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(caller[k] != clone['caller_route'][k] for k in ('start', 'allocations', 'coordinates', 'callback_public_point'))
            or any(machine['linked_symbols'][name] != [clone['functions'][name][k] for k in ('pc', 'bytes', 'sha256')]
                   for name in ('EC_KEY_check_key', 'ossl_ec_key_public_check_quick'))):
        raise ValueError('validated signer key selects a different copied point or key-check routine')
    if (caller['decodes'] != [['zdst', 't0'], ['xdst', 'outer_x'], ['ydst', 'outer_y']]
            or caller['range_outputs'] != ['outer_x', 'outer_y']
            or caller['field_program'] != setter['steps'] or caller['compared'] != setter['compare']
            or machine['named_group_cofactors'] != dict.fromkeys(('named', 'duplicated', 'key_attached'), 'top 1, sign 0, word 1')
            or set(caller['absent_calls']) != {'EC_POINT_mul', 'ossl_ec_key_private_check', 'ossl_ec_key_pairwise_check'}
            or not {'VALID_KEY_DECODE_BOTH', 'VALID_KEY_ORDER'}.issubset(math['closed'])
            or math['stock_replay']['stock_sources_sha256'] != evidence[P384_SEC1]['hol']['stock_sources_sha256']):
        raise ValueError('signer key validation differs on affine coordinates, curve equation or group order')
    return {'proof_sha256': RECEIPTS[P384_KEY_CHECK], 'key_check': caller['validation_entry'],
            'native_public_key_check': caller['quick_entry'], 'validated_coordinates': ['x', 'y'],
            'finite_public_key_has_full_group_order': True, 'requires_native_storage_and_field_contracts': True}


def selected_signing_key_identity(client, source, encodings, evidence):
    record = evidence[SIGNING_KEY_IDENTITY]
    parents = (P384_SEC1, P384_KEY_FILTER, P384_KEY_OCTETS, P384_COMPRESSED, P384_SET_AFFINE, P384_WIRE_EQUATION)
    shape = record['format']
    scope = record['scope']
    if (record['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or (record['client_sha256'], record['source_revision']) != (client, source)
            or (shape['compressed_tags'], shape['compressed_bytes']) != (encodings['49'], 49)
            or ([shape['uncompressed_tag']], shape['uncompressed_bytes']) != (encodings['97'], 97)
            or record['point_identity_hol']['stock_sources_sha256'] != evidence[P384_SEC1]['hol']['stock_sources_sha256']
            or not {'SIGNING_KEY_BYTES_INJECTIVE', 'SIGNING_KEY_DECODE_PRESERVED', 'SIGNING_KEY_OBSERVER'}.issubset(
                record['point_identity_hol']['closed'])
            or shape['invalid_prefix_hex'] != 'ff' or shape['unliftable_canonical_compressed_retains_wire'] is not True
            or scope['checked_field_equation_before_compressing_uncompressed'] is not True
            or scope['invalid_input_identity_fibers_are_singletons'] is not True
            or scope['positive_curve_membership_by_format_alone'] is not False
            or scope['application_verdict_conditional_on_point_based_native_verification'] is not True
            or scope['application_oracle_answer_requires_matching_verdict'] is not True):
        raise ValueError('signing key identity selects a different curve, point encoding or validation contract')
    return {'proof_sha256': RECEIPTS[SIGNING_KEY_IDENTITY], 'valid_identity': 'compressed SEC1',
            'preserves_distinct_invalid_inputs': True, 'requires_native_verdict_on_the_decoded_point': True}


def selected_signer_key(client, source, evidence):
    parser, decoder = evidence[P384_KEY_FILTER], evidence[P384_KEY_OCTETS]
    raw_parents = (P384_CALLER_WIDTH, P384_IMPORT, P384_VERDICT, P384_DISPATCH, P384_SCALARS)
    if (any((r['client_sha256'], r['source_revision']) != (client, source) for r in (parser, decoder))
            or parser['parents_sha256'] != {p: RECEIPTS[p] for p in (CLIENT_CERTIFICATES, P384_EQUATION)}
            or decoder['parents_sha256'] != {p: RECEIPTS[p] for p in raw_parents}):
        raise ValueError('signer key proof selects different client or predecessor evidence')
    encodings = parser['accepted_encodings']
    profile = parser['profile']
    native = decoder['public_vectors']['entries']['application_encoding']
    prime = evidence[P384_AFFINE]['arithmetic']['field_prime_hex']
    if (encodings != {'49': [2, 3], '97': [4]} or parser['other_lengths_accepted'] is not False
            or parser['zero_coordinate_in_field'] is not True or parser['coordinate_upper_bound_inclusive'] is not False
            or profile['published_content_and_end_offsets'] != [368, 376]
            or profile['encoded_point_starts_at_content_plus'] != 1 or profile['excluded_unused_bits_byte'] is not True
            or profile['der_read_tags'] != [48, 3] or profile['store_free_return'] is not True
            or any(parser['native_proofs'][solver]['profile_prologue']['registers'].get('x21') != 'entry X0 DER bytes'
                   for solver in ('Z3', 'Bitwuzla'))
            or parser['routines']['p384_signature15canonical_point'] != [native[k] for k in ('pc', 'bytes', 'sha256')]
            or parser['field_prime']['big_endian'] != prime or decoder['prime'] != '0x' + prime):
        raise ValueError('signer key encoding, certified span or selected field differs')

    entries = decoder['native_entries']
    importer = evidence[P384_IMPORT]['native_functions']['BN_bin2bn']
    if (entries['BN_bin2bn'] != {'bytes': importer['bytes'], 'pc': importer['address'], 'sha256': importer['sha256']}
            or decoder['group_method'] != evidence[P384_POINT_MUL]['group_method']
            or decoder['case_partition'] != {'Z3': 'unsat', 'Bitwuzla': 'unsat'}):
        raise ValueError('signer key decoder selects a different method, partition or unsigned import')
    setters = {}
    for width, tags in encodings.items():
        label = 'compressed' if width == '49' else 'affine'
        setter = entries['EC_POINT_set_' + label + '_coordinates']['pc']
        for tag in tags:
            case = decoder['cases'][f'tag_{tag:02}_exact_x1_y1_parity1']
            import_calls = [call for name, call in case['helper_calls'] if name == 'BN_bin2bn']
            if (case['outcome'] != label or case['end'] != setter
                    or import_calls != (['0x3d1034'] if width == '49' else ['0x3d1034', '0x3d10cc'])):
                raise ValueError('admitted signer key takes a different coordinate setter or coordinate slice')
        setters[width] = setter
    copied = evidence[P384_KEY_COPY]
    route = copied['caller_route']
    equation = evidence[P384_EQUATION]['callback']
    if ((copied['client_sha256'], copied['client_source_revision']) != (client, source)
            or copied['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_IMPORT, P384_ORDER, P384_DISPATCH, P384_SCALARS)}
            or set(copied['coordinate_widths']) != {str(i) for i in range(7)}
            or route['coordinates'] != ['x', 'y', 'z'] or route['callback_public_point'] != '0x3cb98c'
            or copied['callback_comparison'] != equation['root'] or copied['callback_replayed_paths'] != equation['paths']):
        raise ValueError('copied signer key selects different coordinates or signature callback')
    return {'proof_sha256': {p: RECEIPTS[p] for p in (P384_KEY_FILTER, P384_KEY_OCTETS, P384_KEY_COPY)},
            'copied_point_in_signature_callback': route['callback_public_point'],
            'signing_identity': selected_signing_key_identity(client, source, encodings, evidence),
            'coordinate_reconstruction': selected_key_coordinates(client, source, evidence, encodings),
            'native_validation': selected_key_validation(client, source, evidence),
            'certified_encodings': encodings, 'coordinate_setter_entries': setters,
            'requires_der_and_storage_contracts': True}


def selected_affine_verdict(client, source, evidence):
    item = evidence[P384_AFFINE_VERDICT]
    parents = (P384_AFFINE, P384_EQUATION, P384_FIELD_INVERSION, P384_MONT_CONTEXT, P384_MONT_DECODE,
               P384_MONT_PRODUCT, P384_MONT_SHORT, P384_NATIVE_CONTRACT, P384_REMAINDER, P384_VERDICT, P384_WIDE)
    if (item['client_sha256'] != client or item['source_revision'] != source
            or item['schema'] != 'p384-affine-verdict-bridge/v1'
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(evidence[p]['client_sha256'] != client for p in parents)):
        raise ValueError('affine verdict links a different client or proof')
    bridge, scope, native = item['bridge'], item['scope'], item['native']
    ctx = evidence[P384_MONT_CONTEXT]['contexts']
    expected_scope = {'admitted_signature_scalars': True, 'completed_value_preserving_blinding_required': True,
                      'correct_group_result_and_coordinate_storage_required': True, 'hardware_observation': False,
                      'proves_offer_approval': False, 'proves_point_multiplication': False,
                      'successful_storage_and_ordinary_abi': True}
    if (scope != expected_scope or item['field_hex'] != '0x'+ctx['field']['modulus_hex']
            or item['order_hex'] != '0x'+ctx['order']['modulus_hex']
            or item['aliased_division_input_tops'] != list(range(13))
            or item['windows_per_division'] != [1,1,1,1,1,1,1,2,3,4,5,6,7]
            or item['normalized_descriptors'] != 91 or set(item['square_input_tops']) != set(map(str,range(7)))
            or item['square_input_tops']['6']['square_body_pcs'] != 249
            or bridge['point_mul_call'] != evidence[P384_NATIVE_CONTRACT]['consumer']['point_mul']
            or [bridge[k] for k in ('affine_call', 'ordinary_square_call', 'square_return', 'square_entry',
                                    'aliased_division_transfer', 'division_entry', 'order_reduction_call',
                                    'comparison_call', 'signature_test', 'success', 'reject')]
            != ['0x3cbca0', '0x3d36a8', '0x3d36ac', '0x3a80ac', '0x3a80f4', '0x3a32d8',
                '0x3cbcb8', '0x3cbcc8', '0x3831ac', '0x3831b0', '0x383440']
            or bridge['group_verdict_theorem'] not in evidence[P384_EQUATION]['hol']['closed']
            or bridge['coordinate_theorem'] not in evidence[P384_AFFINE]['arithmetic']['closed_theorems']
            or bridge['callback_status'] != {'infinity': -1, 'equality': 1, 'inequality': 0}
            or native['callback_status'] != {'different': 0, 'equal': 1, 'high_x_different': 0, 'high_x_equal': 1,
                                             'infinity': -1} or native['high_x_minus_n'] != 2
            or native['square_inputs'] != 25 or native['square_significant_widths'] != list(range(13))):
        raise ValueError('affine verdict changes a native operation, numerical scope or status')
    return {'proof_sha256': RECEIPTS[P384_AFFINE_VERDICT], 'coordinate_theorem': bridge['coordinate_theorem'],
            'group_verdict_theorem': bridge['group_verdict_theorem'], 'square_call': bridge['ordinary_square_call'],
            'aliased_field_division': bridge['aliased_division_transfer'], 'callback_status': bridge['callback_status'],
            'signature_test': bridge['signature_test'], 'scope': scope}


def selected_ctr_device_fallback(client, source, evidence):
    item = evidence[P384_CTR_DEVICE_FALLBACK]
    direct = evidence[P384_CTR_PRIMARY_SOURCE]
    if (item['schema'] != 'selected-primary-device-fallback-v1'
            or any(p['client_sha256'] != client or p['source_revision'] != source for p in (direct, item))
            or item['parents_sha256'] != {P384_CTR_PRIMARY_SOURCE: RECEIPTS[P384_CTR_PRIMARY_SOURCE]}
            or item['linked']['ossl_pool_acquire_entropy'] != direct['linked']['ossl_pool_acquire_entropy']
            or item['result']['direct_data_returns_max'] != direct['result']['maximum_direct_returning_calls']):
        raise ValueError('native device fallback changes the selected primary or pool identity')
    keys = ('result', 'scope', 'cache', 'versions', 'readiness', 'low_fd_readiness', 'readiness_results',
            'device_admission', 'device_steps', 'pool_cuts', 'device_indices', 'joined_handoffs', 'strict_verus',
            'finite_counts', 'semantic_controls', 'linked')
    verified = json.dumps([item[k] for k in keys], sort_keys=True).encode()
    if hashlib.sha256(verified).hexdigest() != '868e08cb7d8e4d4d77ef88b20d7c5fb7ed7ccbc0ace5fce1e9a3085c5df73064':
        raise ValueError('native device fallback changes the source, startup, reads, release or distribution')
    return {'proof_sha256': RECEIPTS[P384_CTR_DEVICE_FALLBACK], 'primary_source': RECEIPTS[P384_CTR_PRIMARY_SOURCE],
            'result': item['result'], 'scope': item['scope']}


def selected_ctr_primary_source(client, source, evidence):
    item = evidence[P384_CTR_PRIMARY_SOURCE]
    parent = evidence[P384_CTR_PARENT_SEED]
    initial = evidence[P384_CTR_INSTANTIATION]
    if (item['schema'] != 'selected-primary-seed-source-v1' or
            any(r['client_sha256'] != client or r['source_revision'] != source for r in (item, parent, initial)) or
            item['parents_sha256'] != {p: RECEIPTS[p] for p in (P384_CTR_PARENT_SEED, P384_CTR_INSTANTIATION)} or
            item['initial_AES_handoff'] != initial['linked_personalization'] or
            item['linked']['drbg_ctr_instantiate']['sha256'] != initial['linked']['drbg_ctr_instantiate']['sha256']):
        raise ValueError('native primary seed changes the selected client, parent or initial AES method')
    sections = ('result', 'scope', 'strict_verus', 'semantic_controls', 'linked', 'direct_iterations', 'primary_boot', 'root_provider')
    body = json.dumps([item[k] for k in sections], sort_keys=True).encode()
    if hashlib.sha256(body).hexdigest() != '3dbaae5cc2f137761a70cbf123e4fbaf750cfc4135632cdbc392bfd729da9b53':
        raise ValueError('native primary seed changes the kernel source, byte law, retry bound or scope')
    if set(item['archived']) != {'cortex-a53', 'max'} or any(
            item['archived'][cpu] != [dict(input_sha256=event['input_sha256'], **{'accepted_signature': True, 'credited_bits': 384, 'distinct_source_primary_child': True, 'first_primary_output_fills_child': True, 'flags': 0, 'mixed_offsets': [0, 1, 2, 3, 4, 5, 6, 7], 'personalization_bytes': 29, 'primary_epoch': 2, 'primary_requested_strength': 256, 'requested_bytes': 48, 'returned_bytes': 48, 'same_allocation_at_primary': True, 'separate_nonce_bytes': 0, 'source_strength_parameter': 1024, 'syscall': 278}) for event in parent['archived'][cpu]]
            for cpu in ('cortex-a53', 'max')):
        raise ValueError('native primary seed changes the historical kernel, primary or child handoff')
    return {'proof_sha256': RECEIPTS[P384_CTR_PRIMARY_SOURCE], 'parent_seed': RECEIPTS[P384_CTR_PARENT_SEED],
            'initial_state': RECEIPTS[P384_CTR_INSTANTIATION], 'result': item['result'], 'scope': item['scope']}


def selected_ctr_parent_seed(client, source, evidence):
    item = evidence[P384_CTR_PARENT_SEED]
    parents = (P384_CTR_INSTANTIATION, P384_RESEED_SCALAR_CONTINUITY, P384_DRBG_CTR_STREAM,
               P384_RESEED_AES_PHYSICAL, P384_CTR_RESEED_TRANSITION, P384_CTR_BLOCK_STATE)
    if (item['schema'] != 'selected-native-ctr-parent-seed-v1' or item['client_sha256'] != client or item['source_revision'] != source
            or any(evidence[p]['client_sha256'] != client or evidence[p]['source_revision'] != source for p in parents)
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['result'] != {'BCC_three_lane_batches': 3, 'DF_input_bytes': 8, 'DF_padded_bytes': 32, 'additional_input': 'own parent address as eight little-endian bytes', 'child_seed_allocation_is_parent_output': True, 'exact_seed_support_upper_bound': 39402006196394479212279040100143613804732363002753498081677580449219658047938081222151186439693469637997752137809920, 'issued_seed_bytes': 48, 'output_counters': [1, 2, 3], 'parent_AES_blocks_without_reseed': 21, 'parent_generate_strength': 256, 'parent_request_bits': 384, 'reused_DF_bytes_at_successor': 48, 'successor_counters': [4, 5, 6], 'uniform_seed_event_gap_denominator': 115792089237316195423570985008687907853269984665640564039457584007913129639936, 'uniform_seed_event_gap_numerator': 1020847100762815390390123822295304634366, 'unsupported_uniform_tickets': 347376267711948586270712955026063723559129389263079815191446002808875852496896} or item['scope'] != {'checked_additional_input_path': 'ready AES-256/DF parent, guard does not trigger reseed', 'default_method_tables_and_matching_live_keys': True, 'due_reseed_handoff_and_failure_cleanup': True, 'due_reseed_internals_with_address_derived': False, 'entropy_distribution': False, 'internal_test_applies_to_public_transcript': False, 'operator_release': False, 'ready_parent_and_reported_clock_pid_upstream_epoch': True, 'successful_ordinary_allocation_and_lock': True, 'uniform_distinct_seed_law': False, 'upstream_OS_seed_origin': False}
            or item['physical_inverse'] != evidence[P384_RESEED_SCALAR_CONTINUITY]['left_inverse']):
        raise ValueError('native parent seed changes the child, parent, AES inverse, support or scope')
    keys = ('parent_updates', 'failed_provider_prefixes', 'issuance', 'strict_verus', 'native_controls', 'public_vectors', 'linked')
    if hashlib.sha256(json.dumps([item[k] for k in keys], sort_keys=True).encode()).hexdigest() != '9c041a656a36e5e5b7537439f7f9b3751e750ac2dedb2c65eef91579de0d187b':
        raise ValueError('native parent seed changes the methods, publication, DF cache, failed prefixes, weighted law or public vectors')
    if (set(item['archived']) != {'max','cortex-a53'} or any(
            item['archived'][cpu] != [dict(input_sha256=o['input_sha256'], **{'additional_bytes': 8, 'child_received_same_allocation': True, 'issued_three_blocks_from_one_table': True, 'parent_AES_blocks': 21, 'parent_generate_strength': 256, 'parent_request_bits': 384, 'reseed_before_parent_output': False, 'sentinel_len': 1, 'signature_status': 1}) for o in evidence[P384_CTR_INSTANTIATION]['archived'][cpu]]
            for cpu in ('cortex-a53','max'))):
        raise ValueError('native parent seed changes an archived child, parent output or consecutive hardware table')
    return {'proof_sha256': RECEIPTS[P384_CTR_PARENT_SEED], 'child_instantiation': RECEIPTS[P384_CTR_INSTANTIATION],
            'physical_stream': RECEIPTS[P384_DRBG_CTR_STREAM], 'result': item['result'], 'scope': item['scope']}


def selected_ctr_instantiation(client, source, evidence):
    item = evidence[P384_CTR_INSTANTIATION]
    parents = (P384_RESEED_SCALAR_CONTINUITY, P384_DRBG_CTR_STREAM, P384_RESEED_AES_PHYSICAL, P384_CTR_RESEED_TRANSITION)
    if (item['schema'] != 'selected-native-ctr-instantiation-v1' or item['client_sha256'] != client or item['source_revision'] != source
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(evidence[p]['client_sha256'] != client or evidence[p]['source_revision'] != source for p in parents)
            or item['result'] != {'BCC_three_lane_batches': 7, 'DF_input_bits': 616, 'DF_input_bytes': 77, 'DF_length_field_units': 'bytes', 'DF_padded_bytes': 96, 'alg_state_bytes': 176, 'cleansed_initial_seed_bytes': 48, 'combined_request_bits': 384, 'common_child_bytes': 288, 'default_personalization': '4f70656e53534c204e495354205350203830302d393041204452424700', 'expansion_blocks': 3, 'explicit_nonce_bytes': 0, 'fixed_BCC_key': '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f', 'initial_V_bytes': 16, 'initial_generate_count': 1, 'initial_key_bytes': 32, 'new_EVP_context_bytes': 192, 'original_archive_subsequent_reseed_bytes': 32, 'parent_generation_strength': 256, 'parent_seed_bytes': 48, 'personalization_bytes': 29, 'physical_AES_blocks': 27, 'successful_common_state': 1, 'zero_key_counter_blocks': [1, 2, 3]} or item['scope'] != {'arbitrary_seed_lengths': False, 'consumer_first_draw_without_intervening_reseed': False, 'correct_live_provider_fetch_and_generic_method_initialization': True, 'entropy_distribution': False, 'ideal_cipher_or_AES_security_bound': False, 'numeric_sources_and_tables': 'pinned AES-capable ARM64 client', 'operator_release': False, 'ordinary_fresh_nonoverlapping_16_aligned_malloc': True, 'prediction_resistance': False, 'returning_clock_and_ordinary_free': True, 'selected_ready_EVP_storage_and_dispatch_tables': True, 'successful_parent_generate_and_strength_query': True, 'symbolic_seed_and_personalization': True, 'unbounded_context_lifetime': False}):
        raise ValueError('native CTR instantiation changes the client, parents, initial state formula or domain')
    code_sections = ('allocations', 'configurations', 'state_allocation', 'constructor', 'common_instantiate', 'first_key_install', 'linked_personalization', 'symbolic_personalization', 'reported_failures', 'semantic_controls', 'public_known_states', 'linked')
    actual = hashlib.sha256(json.dumps([item[k] for k in code_sections], sort_keys=True).encode()).hexdigest()
    if actual != '4faf252674e9088de6a80f65258bc2652a3cc14ff2baef3dcb6552f62efc97db':
        raise ValueError('native CTR instantiation changes an allocation, seed handoff, physical update, negative control or public known state')
    if (set(item['archived']) != {'max','cortex-a53'} or any(
            item['archived'][cpu] != [dict(input_sha256=r['input_sha256'], **{'combined_input_cleaned': True, 'parent_generate_strength': 256, 'physical_AES_blocks': 27, 'prior_key_widths': [0, 32, 32, 0], 'same_ECB_table_at_next_reseed': True, 'seed_bytes': 48, 'setup_contexts': 3, 'signature_status': 1})
            for r in evidence[P384_RESEED_SCALAR_CONTINUITY]['archived'][cpu]] for cpu in ('max','cortex-a53'))):
        raise ValueError('native CTR instantiation changes an original signature, child or physical schedule')
    return {'proof_sha256': RECEIPTS[P384_CTR_INSTANTIATION], 'post_reseed_handoff': RECEIPTS[P384_RESEED_SCALAR_CONTINUITY],
            'physical_AES': RECEIPTS[P384_RESEED_AES_PHYSICAL], 'result': item['result'], 'scope': item['scope']}


def selected_reseed_scalar_continuity(client, source, evidence):
    item = evidence[P384_RESEED_SCALAR_CONTINUITY]
    parents = (P384_DRBG_CTR_STREAM, P384_CTR_POST_RESEED, P384_CTR_RESEED_TRANSITION,
               P384_CTR_BLOCK_STATE, P384_RETAINED_DRAW, P384_PRIVATE_BLINDING)
    if (item['client_sha256'] != client or item['source_revision'] != source
            or any(evidence[p]['client_sha256'] != client or evidence[p]['source_revision'] != source for p in parents)
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['result'] != {'cleansed_seed_bytes': 32, 'common_physical_schedule_within_draw': True, 'common_raw_AES_key_required_for_scalar_bound': False, 'comparison_eligible_imports': 99, 'distinct_output_blocks': 3, 'first_counter_offset': 1, 'permutation_assumption': False, 'returning_attempt_cap': 100, 'schedules_preserved_bytes_each': 244, 'smallest_possible_import_lower_bound': 340282366920938463463374607431768211458} or item['scope'] != {'arbitrary_byte_fragment_or_fallback': False, 'clock_gettime_writes_its_timespec_only': True, 'default_contexts_and_ARM_method_tables': True, 'entropy_law': False, 'global_schedule_lifetime': False, 'ideal_cipher_probability': False, 'initial_cipher_object_construction': False, 'liveness_or_signature_success_from_draw': False, 'operator_release': False, 'ordinary_free_preserves_other_live_objects': True, 'owned_separate_live_objects': True, 'returning_parent_seed': True, 'successful_returning_reseed': True} or item['left_inverse'] != {'byte_table_cases': 256, 'conclusion': 'left inverse for every input block and every fixed 15-round-key table', 'doubling_cases': 256, 'independent_schedule_bits': 1920, 'input_bits': 128, 'inverted_substitutions': 224, 'rounds': 14, 'table_sha256': 'c2d8e5eed6cbebd8625fc18f81486a7733c04f9b0129ffbe974c68b90308b4f2'}
            or item['semantic_controls'] != {'cleanse retains nonzero seed data': '0x41f0c0', 'collapse two actual S-box outputs': 'finite inverse', 'discard return from parent epoch query': '0x4f037c', 'exclude smallest allowed triple': 'rejected postcondition', 'parent epoch overwrites child state pointer': '0x4f037c', 'remove an inverse-column coefficient': 'arbitrary-input inverse', 'reseed tail replaces CTR with ECB handle': '0x4f2c50', 'stop one draw early': 'rejected postcondition', 'use wrong EVP for first post-reseed IV': '0x4f21b8'} or item['reseed_tail'] != {'first_rekey_return': '0x4f2c4c', 'instructions_after_first_rekey': 19, 'last_ret': '0x4f2ed0', 'reseed_steps': 684, 'second_rekey_return': '0x4f2c6c'}
            or item['strict_verus_obligations'] != 49 or item['staged_modules_sha256'] != {'history': '8ab191b6900481310cf8ce6e729828fa37aa3abf7c481b82b7ba26b2a9f1a39d', 'law': '7ccc4d6e67277ce834a396258f31aa2b6167c7f6586838b03b433e80a3109627', 'scalar': '8e0e1bb634f995141f65f36c547961495e2312f6b71edcab5cd57ba475b25a15', 'support': '396c1dd55b35a6ba7e504baffcb13995abe824255154eec7b0e3d4c5b627bb92'}
            or item['split_stream_frames'] != {'exact boundary': {'caller_instructions': 363, 'nonstack_write_sites': [['CTR_state', 84, 1], ['CTR_state', 85, 1], ['CTR_state', 86, 1], ['CTR_state', 87, 1], ['CTR_state', 88, 1], ['CTR_state', 89, 1], ['CTR_state', 90, 1], ['CTR_state', 91, 1], ['CTR_state', 92, 1], ['CTR_state', 93, 1], ['CTR_state', 94, 1], ['CTR_state', 95, 1], ['CTR_state', 96, 1], ['CTR_state', 96, 4], ['CTR_state', 97, 1], ['CTR_state', 98, 1], ['CTR_state', 99, 1]], 'ordered_calls': ['IV', 'CTR']}, 'one then two': {'caller_instructions': 396, 'nonstack_write_sites': [['CTR_state', 84, 1], ['CTR_state', 85, 1], ['CTR_state', 86, 1], ['CTR_state', 87, 1], ['CTR_state', 88, 1], ['CTR_state', 89, 1], ['CTR_state', 90, 1], ['CTR_state', 91, 1], ['CTR_state', 92, 1], ['CTR_state', 93, 1], ['CTR_state', 94, 1], ['CTR_state', 95, 1], ['CTR_state', 96, 1], ['CTR_state', 96, 4], ['CTR_state', 97, 1], ['CTR_state', 98, 1], ['CTR_state', 99, 1]], 'ordered_calls': ['IV', 'CTR', 'IV', 'CTR']}, 'ordinary': {'caller_instructions': 323, 'nonstack_write_sites': [['CTR_state', 84, 1], ['CTR_state', 85, 1], ['CTR_state', 86, 1], ['CTR_state', 87, 1], ['CTR_state', 88, 1], ['CTR_state', 89, 1], ['CTR_state', 90, 1], ['CTR_state', 91, 1], ['CTR_state', 92, 1], ['CTR_state', 93, 1], ['CTR_state', 94, 1], ['CTR_state', 95, 1], ['CTR_state', 96, 1], ['CTR_state', 96, 4], ['CTR_state', 97, 1], ['CTR_state', 98, 1], ['CTR_state', 99, 1]], 'ordered_calls': ['IV', 'CTR']}, 'two then one': {'caller_instructions': 396, 'nonstack_write_sites': [['CTR_state', 84, 1], ['CTR_state', 85, 1], ['CTR_state', 86, 1], ['CTR_state', 87, 1], ['CTR_state', 88, 1], ['CTR_state', 89, 1], ['CTR_state', 90, 1], ['CTR_state', 91, 1], ['CTR_state', 92, 1], ['CTR_state', 93, 1], ['CTR_state', 94, 1], ['CTR_state', 95, 1], ['CTR_state', 96, 1], ['CTR_state', 96, 4], ['CTR_state', 97, 1], ['CTR_state', 98, 1], ['CTR_state', 99, 1]], 'ordered_calls': ['IV', 'CTR', 'IV', 'CTR']}}
            or item['native_private_return'] != evidence[P384_RETAINED_DRAW]['native_routes']['success']
            or item['native_import'] != evidence[P384_PRIVATE_BLINDING]['private_draw']['success']
            or item['native_range'] != evidence[P384_PRIVATE_BLINDING]['range_step']):
        raise ValueError('post-reseed scalar continuity changes the established client, state, inverse or source reader')
    if (set(item['state_handoff']) != {'True','False'} or any(
            item['state_handoff'][str(locked)] != dict(parent_lock=locked, **{'calls': ['return parent seed', 'returned final reseed rekeys', 'clock_gettime', 'original parent parameter callback', 'free cleared original seed', 'same child generates'], 'claims': 275, 'explicit_nonstack_writes': [['allocated 32-byte seed', 0, 8], ['allocated 32-byte seed', 8, 8], ['allocated 32-byte seed', 16, 8], ['allocated 32-byte seed', 24, 8], ['caller output', 0, 16], ['caller output', 16, 16], ['caller output', 32, 16], ['child CTR state', 84, 1], ['child CTR state', 85, 1], ['child CTR state', 86, 1], ['child CTR state', 87, 1], ['child CTR state', 88, 1], ['child CTR state', 89, 1], ['child CTR state', 90, 1], ['child CTR state', 91, 1], ['child CTR state', 92, 1], ['child CTR state', 93, 1], ['child CTR state', 94, 1], ['child CTR state', 95, 1], ['child CTR state', 96, 1], ['child CTR state', 97, 1], ['child CTR state', 98, 1], ['child CTR state', 99, 1], ['same child', 184, 4], ['same child', 192, 8], ['same child', 208, 4], ['same child', 216, 4], ['same child', 232, 4]], 'instructions': 590, 'protected_schedule_bytes_per_context': 244, 'returned_seed_cleansed_bytes': 32}) for locked in (False,True))):
        raise ValueError('post-reseed scalar continuity changes a native store footprint, successor or live schedule')
    if (set(item['archived']) != {'max','cortex-a53'} or any(
            item['archived'][cpu] != [dict(input_sha256=r['input_sha256'], **{'cleared_parent_seed': True, 'draw_bytes': 48, 'range_comparisons': 1, 'reseed_seed_bytes': 32, 'same_imported_bignum_at_field_encoding': True, 'same_output_span_at_import': True, 'same_reseed_schedules_at_ctr_and_ecb': True, 'signature_status': 1})
                for r in evidence[P384_DRBG_CTR_STREAM]['native_archives'][cpu]] for cpu in ('max','cortex-a53'))):
        raise ValueError('post-reseed scalar continuity changes a real signature, returned span or coordinate destination')
    return {'proof_sha256': RECEIPTS[P384_RESEED_SCALAR_CONTINUITY], 'physical_stream': RECEIPTS[P384_DRBG_CTR_STREAM],
            'post_reseed': RECEIPTS[P384_CTR_POST_RESEED], 'result': item['result'], 'scope': item['scope']}


def selected_drbg_ctr_stream(client, source, evidence):
    item = evidence[P384_DRBG_CTR_STREAM]
    physical = evidence[P384_RESEED_AES_PHYSICAL]
    generation = evidence[P384_CTR_BLOCK_STATE]
    parents = (P384_RESEED_AES_PHYSICAL, P384_CTR_BLOCK_STATE)
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(row['client_sha256'] != client or row['source_revision'] != source for row in (item,physical,generation))
            or item['linked']['EVP_CipherUpdate'] != physical['linked']['EVP_CipherUpdate']
            or item['linked']['aes_v8_set_encrypt_key'] != physical['linked']['aes_v8_set_encrypt_key']
            or any(item['linked']['drbg_ctr_generate'][k] != generation['linked']['drbg_ctr_generate'][k]
                   for k in ('pc','bytes','sha256'))
            or item['result'] != {'arm_kernel_variants': 2, 'counter_bits': 128, 'ctr32_positive_blocks': [1, 2, 3], 'key_counter_offsets': [4, 5], 'output_counter_offsets': [1, 2, 3], 'provider_schedule_offset': 192, 'ready_iv_width_cases': ['cached 16', 'uncached -1'], 'return_bytes': 48, 'same_key_installed_in_ecb_and_ctr': True, 'v_counter_offset': 6} or item['scope'] != {'aligned_whole_blocks': True, 'arbitrary_partial_byte_stream': False, 'arm_aes_capability': True, 'callee_saved_simd_low_bits': 64, 'entropy_law': False, 'entry_contexts_match_DRBG_key': True, 'fast_kernel_requires_eor3': True, 'fixed_AES256_width': True, 'initial_context_lifetime': False, 'live_owned_disjoint_state': True, 'no_additional_input': True, 'operator_release': False, 'real_to_ideal_AES': False, 'software_fallback': False, 'usable_existing_fetched_provider': True} or item['semantic_controls'] != {'discard first EOR3 result': '0x3f270c', 'discard source IV copy': '0x50daf4', 'duplicate SIMD save slot': '0x3f1e28', 'force key-set flag clear': '0x50db94', 'lose low counter write': '0x437a8c', 'omit carry into high 96 bits': '0x437abc', 'reuse a wrong low word': '0x3f28ac', 'supply wrong schedule slot': '0x511aec'}
            or item['byte_certificate'] != {'applications': {'byte XOR': 45160, 'byte substitution': 11200, 'multiply by 02': 15392}, 'certificate_sha256': 'dfb1eed7bcd7106189f84cfd760440cf156c874e856febb907a143332f1e6c5b', 'universal_shapes': 8} or item['feature_tables'] != {'False': {'claims': 14, 'hardware': False, 'instructions': 10, 'table': '0x5c6a18'}, 'True': {'claims': 14, 'hardware': True, 'instructions': 10, 'table': '0x5c6a00'}}
            or item['generator_routes'] != {'exact boundary': {'calls': ['load IV', 'CTR 48', 'ECB 48', 'rekey ECB', 'rekey CTR'], 'ecb_state_blocks': [4, 5, 6], 'output_bytes': 48}, 'one then two': {'calls': ['load IV', 'CTR 16', 'load IV', 'CTR 32', 'ECB 48', 'rekey ECB', 'rekey CTR'], 'ecb_state_blocks': [4, 5, 6], 'output_bytes': 48}, 'ordinary': {'calls': ['load IV', 'CTR 48', 'ECB 48', 'rekey ECB', 'rekey CTR'], 'ecb_state_blocks': [4, 5, 6], 'output_bytes': 48}, 'two then one': {'calls': ['load IV', 'CTR 32', 'load IV', 'CTR 16', 'ECB 48', 'rekey ECB', 'rekey CTR'], 'ecb_state_blocks': [4, 5, 6], 'output_bytes': 48}} or item['iv_refresh'] != {'False': {'active_iv_offset': 32, 'actual_memcpy_calls': 2, 'buffered_position': 0, 'claims': 172, 'entry_cached_iv': False, 'final_cached_iv_length': 16, 'instructions': 379, 'preserved_schedule_bytes': 244, 'saved_iv_offset': 0}, 'True': {'active_iv_offset': 32, 'actual_memcpy_calls': 2, 'buffered_position': 0, 'claims': 87, 'entry_cached_iv': True, 'final_cached_iv_length': 16, 'instructions': 167, 'preserved_schedule_bytes': 244, 'saved_iv_offset': 0}}
            or item['rekeys'] != {'1/0': {'claims': 84, 'instructions': 139, 'key_set_on_return': True, 'mode': 1, 'physical_install_pc': '0x4905f0', 'previous_iv_set': False, 'raw_key_bytes': 32}, '1/1': {'claims': 85, 'instructions': 143, 'key_set_on_return': True, 'mode': 1, 'physical_install_pc': '0x4905f0', 'previous_iv_set': True, 'raw_key_bytes': 32}, '5/0': {'claims': 84, 'instructions': 139, 'key_set_on_return': True, 'mode': 5, 'physical_install_pc': '0x4905f0', 'previous_iv_set': False, 'raw_key_bytes': 32}, '5/1': {'claims': 85, 'instructions': 143, 'key_set_on_return': True, 'mode': 5, 'physical_install_pc': '0x4905f0', 'previous_iv_set': True, 'raw_key_bytes': 32}} or set(item['native_archives']) != {'cortex-a53','max'}
            or set(item['kernels']) != {f'{k}/{n}/{a}' for k in ('base','eor3') for n in (1,2,3) for a in (0,1)}
            or set(item['provider_updates']) != {f'{n}/{a}/{w}' for n in (1,2,3) for a in (0,1) for w in range(n+1)}):
        raise ValueError('native CTR stream changes its selected client, draw, AES primitives or scope')
    for n in (1, 2, 3):
        for alias in (0, 1):
            for name in ('base','eor3'):
                row = item['kernels'][f'{name}/{n}/{alias}']
                if (row['blocks'] != n or row['output_bytes'] != 16*n or row['in_place'] != bool(alias)
                        or row['preserved_low_simd'] != 8):
                    raise ValueError('native CTR stream changes the hardware kernel, byte count or caller frame')
            for wrap in range(n+1):
                row = item['provider_updates'][f'{n}/{alias}/{wrap}']
                if (row['batches'] != ([wrap,n-wrap] if 0 < wrap < n else [n])
                        or row['next_full_counter_increment'] != n or row['bytes'] != 16*n
                        or row['in_place'] != bool(alias) or row['until_low_wrap'] != (wrap or None)):
                    raise ValueError('native CTR stream changes the linked low-word split or full IV carry')
    for cpu in ('cortex-a53','max'):
        archived = [dict(input_sha256=r['input_sha256'], **{'ctr32': ['0x3f2860'], 'ecb_and_ctr_rekey_same_raw_bytes': True, 'iv_width_cached_at_entry': [False], 'ready_iv_copies': 2, 'status': 1, 'stream_bytes': [48]}) for r in physical['native_archives'][cpu]]
        if (item['native_archives'][cpu] != archived or item['sp800_38a'][cpu] != [{'blocks': 1, 'ciphertext': '601ec313775789a5b7a7f504bbf3d228', 'in_place': False}, {'blocks': 1, 'ciphertext': '601ec313775789a5b7a7f504bbf3d228', 'in_place': True}, {'blocks': 2, 'ciphertext': '601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c5', 'in_place': False}, {'blocks': 2, 'ciphertext': '601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c5', 'in_place': True}, {'blocks': 3, 'ciphertext': '601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c52b0930daa23de94ce87017ba2d84988d', 'in_place': False}, {'blocks': 3, 'ciphertext': '601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c52b0930daa23de94ce87017ba2d84988d', 'in_place': True}]
                or item['public_two_returns'][cpu] != generation['native'][cpu]['public_two_call_sha256']):
            raise ValueError('native CTR stream changes its reached kernel, original public draws or SP 800-38A ciphertext')
    return {'proof_sha256': RECEIPTS[P384_DRBG_CTR_STREAM], 'physical_aes': RECEIPTS[P384_RESEED_AES_PHYSICAL],
            'native_generation': RECEIPTS[P384_CTR_BLOCK_STATE], 'result': item['result'], 'scope': item['scope']}


def selected_reseed_aes_physical(client, source, evidence):
    item = evidence[P384_RESEED_AES_PHYSICAL]
    post = evidence[P384_CTR_POST_RESEED]
    if (item['client_sha256'] != client or item['source_revision'] != source
            or post['client_sha256'] != client or post['source_revision'] != source
            or item['parents_sha256'] != {P384_CTR_POST_RESEED: RECEIPTS[P384_CTR_POST_RESEED]}
            or item['linked']['EVP_CipherUpdate'] != post['linked']['EVP_CipherUpdate']
            or item['result'] != {'admitted_alias': ['exact in-place', 'disjoint'], 'archive_key_installs': 3, 'archive_reseed_update_lengths': [48, 48, 48, 48, 48, 16, 16, 16], 'blocks_per_update': [1, 3], 'key_bytes': 32, 'provider_schedule_offset': 192, 'round_keys': 15, 'schedule_bytes_with_round_count': 244, 'standard': 'FIPS 197 AES-256'} or item['scope'] != {'arm_aes_capability': True, 'ctr_mode_keystream_encryption': False, 'ecb_block_encryption': True, 'full_EVP_init_above_hardware_callback': False, 'ideal_cipher_replacement': False, 'operator_release': False, 'production_entropy': False, 'raw_install_entry': 'cipher_hw_aes_arm_initkey', 'requires_state_and_schedule_lifetime_between_calls': True, 'software_fallback_algorithm': False, 'valid_returning_usable_EVP_and_mode_state': True}
            or item['schedule'] != {'instructions': 198, 'rounds': 14, 'solver_claims': 37, 'stored_round_keys': 15} or item['byte_certificate'] != {'applications': {'byte XOR': 15607, 'byte substitution': 3844, 'multiply by 02': 4992}, 'certificate_sha256': '3cb153ffb344ea2000e79fabff31d43c4aab908e12fe0346a4c06ba73fa698fa', 'universal_shapes': 102}
            or item['feature_tables'] != {'ARM AES': {'claims': 14, 'instructions': 10, 'returned_table': '0x5c69a0'}, 'other': {'claims': 14, 'instructions': 10, 'returned_table': '0x5c69b8'}} or item['semantic_controls'] != {'discard EVP output length': '0x4038dc', 'keep a canceled symbolic byte': 'SMT satisfiable', 'lose key schedule object offset': '0x490680', 'pass decrypt to hardware': '0x511890', 'skip one-block MixColumns': '0x3f0d20', 'skip three-block second-lane MixColumns': '0x3f113c', 'wrong AES-256 SubWord operand': '0x3f0b6c'}
            or item['block_cases'] != {'16/disjoint': {'actual_output_bytes': 16, 'blocks': 1, 'in_place': False, 'instructions': 53, 'solver_claims': 28}, '16/in-place': {'actual_output_bytes': 16, 'blocks': 1, 'in_place': True, 'instructions': 53, 'solver_claims': 28}, '48/disjoint': {'actual_output_bytes': 48, 'blocks': 3, 'in_place': False, 'instructions': 154, 'solver_claims': 42}, '48/in-place': {'actual_output_bytes': 48, 'blocks': 3, 'in_place': True, 'instructions': 154, 'solver_claims': 42}} or item['provider_updates'] != {'16/disjoint': {'calls': ['0x50dc44', '0x511848', '0x3f0d00'], 'claims': 85, 'instructions': 131, 'returned': 16}, '16/in-place': {'calls': ['0x50dc44', '0x511848', '0x3f0d00'], 'claims': 85, 'instructions': 131, 'returned': 16}, '48/disjoint': {'calls': ['0x50dc44', '0x511848', '0x3f0d00'], 'claims': 85, 'instructions': 131, 'returned': 48}, '48/in-place': {'calls': ['0x50dc44', '0x511848', '0x3f0d00'], 'claims': 85, 'instructions': 131, 'returned': 48}} or item['provider_installs'] != {'CTR/0': {'claims': 33, 'instructions': 49, 'mode_function': '0x3f2860', 'schedule_offset': 192}, 'CTR/1': {'claims': 35, 'instructions': 55, 'mode_function': '0x3f1e20', 'schedule_offset': 192}, 'ECB/0': {'claims': 35, 'instructions': 49, 'mode_function': '0x3f0d00', 'schedule_offset': 192}, 'ECB/1': {'claims': 36, 'instructions': 52, 'mode_function': '0x3f0d00', 'schedule_offset': 192}}
            or set(item['native_archives']) != {'cortex-a53','max'}
            or set(item['native_known_answers']) != {'cortex-a53','max'}):
        raise ValueError('physical AES reseed changes its client, implementation, hardware ABI or FIPS scope')
    for cpu in ('max', 'cortex-a53'):
        if (item['native_known_answers'][cpu] != [{'ciphertext': '8ea2b7ca516745bfeafc49904b496089', 'in_place': False, 'round_keys_and_count': '3f9364c622a730554f53814f981c76993b2623bc832d5dee8e41982825122c62', 'vector': 'FIPS 197 AES-256'}, {'ciphertext': '8ea2b7ca516745bfeafc49904b496089', 'in_place': True, 'round_keys_and_count': '3f9364c622a730554f53814f981c76993b2623bc832d5dee8e41982825122c62', 'vector': 'FIPS 197 AES-256'}, {'ciphertext': 'f3eed1bdb5d2a03c064b5a7e3db181f8591ccb10d410ed26dc5ba74a31362870b6ed21b99ca6f4f9f153e7b1beafed1d', 'in_place': False, 'round_keys_and_count': '2c3457034009000351b2dbaf0d0c2ae8e66fc7c186329ef033020c9907a42ded', 'vector': 'SP 800-38A F.1.5'}, {'ciphertext': 'f3eed1bdb5d2a03c064b5a7e3db181f8591ccb10d410ed26dc5ba74a31362870b6ed21b99ca6f4f9f153e7b1beafed1d', 'in_place': True, 'round_keys_and_count': '2c3457034009000351b2dbaf0d0c2ae8e66fc7c186329ef033020c9907a42ded', 'vector': 'SP 800-38A F.1.5'}]
                or item['native_archives'][cpu] != [dict(input_sha256=r['input_sha256'], **{'ecb_lengths': [48, 48, 48, 48, 48, 16, 16, 16], 'expanded_key_bits': [256, 256, 256], 'final_contexts_share_raw_key': True, 'in_place': [False, True, True, True, True, False, False, False], 'used_expansion_schedule': True}) for r in post['archived'][cpu]]):
            raise ValueError('physical AES reseed changes its source operation, context handoff or native known answer')
    return {'proof_sha256': RECEIPTS[P384_RESEED_AES_PHYSICAL], 'post_reseed_scalar_law': RECEIPTS[P384_CTR_POST_RESEED],
            'result': item['result'], 'scope': item['scope'], 'universal_byte_shapes': item['byte_certificate']['universal_shapes']}


def selected_ctr_post_reseed(client, source, evidence):
    item = evidence[P384_CTR_POST_RESEED]
    native = evidence[P384_CTR_RESEED_TRANSITION]
    first = evidence[P384_CTR_FIRST_RETURN]
    parents = (P384_CTR_RESEED_TRANSITION, P384_CTR_FIRST_RETURN)
    cut = item['ancestor_cut']
    if (item['client_sha256'] != client or item['source_revision'] != source
            or any(evidence[p]['client_sha256'] != client or evidence[p]['source_revision'] != source for p in parents)
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(item['linked'][n] != native['linked'][n] for n in ('drbg_ctr_reseed', 'ctr_update'))
            or item['result']['source_events'] != first['result']['events'] or first['experiment']['reseeds'] != 0
            or item['result'] != {'bcc_blocks': 12, 'c': 'C/[D*(D-1)]', 'combined_two_sided_event_error': 'c+(1-c)*post_draw_error', 'derivation': 'AES-256 Block_Cipher_df', 'exact_conditional_key_collision': 'C/[D*(D-1)]', 'expander_chain': 3, 'forced_prior_pair_rows': 'C=D*(D-1) for its reserved label', 'horizon': [1, 100], 'minimum_remaining_blocks': 3, 'next_iv': 'A2 xor W', 'next_key': '(A0 xor Y)||(A1 xor Z)', 'old_counter_blocks': 3, 'parent_bytes': 32, 'post_draw_error': '(O/T)*(n*(F+1)+n*(n-1)/2)/H', 'regular_collision_rows': 'C<=F', 'source_events': ['supported scalar rank interval', 'waiting', 'exhaustion'], 'untouched_table_rows': 'C<=F+(D-2)*I(self-loop key reserved)'} or item['scope'] != {'allows_derived_key_previously_queried': True, 'complete_causal_ideal_history': True, 'deployment_collision_bound': False, 'future_no_reseed_required': True, 'operator_release': False, 'primitive_EVP_contract': True, 'private_storage_frame_contract': True, 'real_AES_replacement': False, 'real_entropy_law': False, 'returned_seed_uniformity_required': False, 'returning_DF_on_32_byte_parent': True} or item['measured'] != {'calls': ['old key on counters 1..3', 'BCC 1', 'BCC 2', 'BCC 3', 'BCC 4', 'install expansion key', 'expand 1', 'expand 2', 'expand 3', 'install final ECB', 'install final CTR'], 'claims': 339, 'instructions': 684}
            or cut != {'complete_sha256': '7ccc4d6e67277ce834a396258f31aa2b6167c7f6586838b03b433e80a3109627', 'excluded_full_alphabet_theorems': ['retained_interval', 'waiting_tail', 'first_exhaustion', 'potential_step', 'potential_lower', 'exhaustion_bound', 'partition'], 'path': 'proof/client-p384-retained-draw/law.rs', 'prefix_bytes': 2910, 'prefix_sha256': 'cf88fa046f0d296dbb410c3347aaa07327aa867204736ecb88dbad9d811c8b79', 'referenced': ['alphabet', 'classified', 'next', 'real_prefix', 'power'], 'staged_sha256': 'b111fc76af7f4bf48f7d121c2026c9e7038b4e86e3c295067b9eebb380a0c1ed'} or cut['complete_sha256'] != first['inputs_sha256'][cut['path']]
            or item['staged_modules_sha256'] != {'coupling': '6a0f28a7cee6a8d6a4fc1900b4ec0e1e5277b41d8d5e99fc3e108b5c893b1578', 'deck': '429057c0a98d79da403b9f4cd3a59ad1dc3307964e8b18bad700d7d80f2faaa1', 'expose': '86e53befbf1834e419d57be15a01075da96ecac117eefb46277c717604eaffe8', 'fibers': '0e05ad40896b51903748ee8a0ea1fe8cda6f3a7d1307b35639fecd9de7f0a6a8', 'history': '8ab191b6900481310cf8ce6e729828fa37aa3abf7c481b82b7ba26b2a9f1a39d', 'joint': '2e9514535ded4b149029ca848e30cdb202797ff70fa07006b0ed5253aa8db90d', 'law': 'b111fc76af7f4bf48f7d121c2026c9e7038b4e86e3c295067b9eebb380a0c1ed', 'mass': '6cdce6b2b7ea5095f94c6a561110158ba9790eff22e94b07a9dd46bfff0b7bb5', 'nativecut': '7c86a24f472de71608f5161fa16e91c420f648afb8c8fe1bd320303dccebb617', 'past': '2ac761df1c1eb930258fa86725608024e0fcd06462b5c52ba877cb3697a2a2a7', 'permutation': '7c1122f973d831051c9d6f37ccfe0e752522d956e702789a2f9bf3de923bc8b9', 'sampling': '123d1f501fb60eeb81e1703f4e502b3543f7f7a0d472c1316816596260dc639f', 'sharp': 'ea1928a9964551af8b4debc6e9892f2f8fc5323a95e6aac263053a73c2a47355', 'support': '396c1dd55b35a6ba7e504baffcb13995abe824255154eec7b0e3d4c5b627bb92', 'transfer': '25a27690acacae8cecb5f05721ab25e2def234653f0f743bc838395b01323e0b'} or item['staged_modules_sha256']['law'] != cut['staged_sha256']
            or item['exact_rational_example'] != {'distinct_reserved_labels': 3, 'prior_cells_at_expansion_key': 0, 'returning_attempts': 100, 'strict_bits': {'self-loop label absent': 254, 'self-loop label present': 127}}
            or item['strict_verus_obligations'] != 152 or item['semantic_controls'] != {'break_second_expansion_link': '0x4f2e58', 'change_native_DF_header_output_length': 'nativecut::measured_inputs', 'discard_a_previously_queried_cell': 'expose::old_query', 'discard_row_weight_on_a_collision': 'joint::add_bound', 'discount_a_forced_reserved_key': 'fibers::covered', 'lose_BCC_input_offset': '0x4f2924', 'redraw_the_second_chain_input': 'expose::real_chain', 'use_first_BCC_block_as_expansion_input': '0x4f2e38'}
            or set(item['archived']) != {'max', 'cortex-a53'}):
        raise ValueError('post-reseed key law changes its client, measured derivation, prior history or suffix')
    for cpu, rows in item['archived'].items():
        if rows != [dict(input_sha256=r['input_sha256'], **{'bcc_blocks_per_round': 3, 'bcc_rounds': 4, 'derivation_function': True, 'expansion_blocks': 3, 'old_counter_blocks': 3, 'seed_bytes': 32, 'selected_final_rekeys': 2, 'subsequent_child_draw_bytes': 48}) for r in native['native'][cpu]]:
            raise ValueError('post-reseed key law changes its archived DF route or CPU')
    return {'proof_sha256': RECEIPTS[P384_CTR_POST_RESEED], 'native_reseed': RECEIPTS[P384_CTR_RESEED_TRANSITION],
            'conditional_first_return': RECEIPTS[P384_CTR_FIRST_RETURN], 'result': item['result'], 'scope': item['scope']}


def selected_ctr_reseed_transition(client, source, evidence):
    item = evidence[P384_CTR_RESEED_TRANSITION]
    state = evidence[P384_CTR_BLOCK_STATE]
    first = evidence[P384_CTR_FIRST_RETURN]
    parents = (P384_CTR_BLOCK_STATE, P384_CTR_FIRST_RETURN)
    if (item['client_sha256'] != client or item['source_revision'] != source
            or any(evidence[p]['client_sha256'] != client or evidence[p]['source_revision'] != source for p in parents)
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or first['experiment']['reseeds'] != 0
            or item['result'] != {'after_output_count': 2, 'generation_after_failed_reseed': False, 'guard_components': ['process ID mismatch', 'enabled unsigned request threshold', 'enabled signed time rollback or elapsed threshold', 'present parent query mismatch'], 'native_claim_solvers': ['Z3', 'Bitwuzla'], 'parent_generate_additional_bytes': 8, 'parent_generate_additional_value': 'own parent object address', 'parent_seed_bytes_on_reseed': 32, 'private_additional_bytes': 0, 'private_draw_bytes': 48, 'reseed_success_count': 1, 'subsequent_requests': 99, 'suffix_limit_for_99': 101} or item['scope'] != {'failed_algorithm_rollback': False, 'future_no_reseed_unconditional': False, 'private_child_ready_AES256': True, 'proves_ideal_seed_freshness': False, 'proves_operator_release': False, 'real_entropy_quality': False, 'reseed_with_external_input': False, 'scoped_child_ctr_update': True, 'scoped_parent_parameter_and_generation_replies': True, 'selected_default_CTR_parent': True} or item['strict_verus_obligations'] != 5
            or item['semantic_controls'] != {'allow_equality_at_request_threshold': 'threshold', 'drop_last_request_of_99': 'after_first_reseed', 'generate_after_failed_reseed': '0x4ef718', 'ignore_parent_epoch': '0x4ef6f0', 'ignore_request_threshold': '0x4ef6b8', 'lose_fork_synchronization': '0x4ef6a0', 'lose_parent_additional_input': '0x4ef458', 'lose_published_seed_pointer': '0x4ef464', 'skip_generation_count_reset': '0x4f0358', 'swap_reseed_constructor_slot': '0x4f0598'} or item['constructor']['reseed'] != item['linked']['drbg_ctr_reseed']['pc']
            or item['constructor']['generate'] != state['constructor']['target']
            or item['linked']['ossl_prov_drbg_generate']['sha256'] != state['linked']['ossl_prov_drbg_generate']['sha256']
            or set(item['guard_paths']) != {format(i, '05b') for i in range(32)}
            or item['nested_reseed']['success']['calls'] != ['parent strength', 'allocate 32', 'parent generate 32', 'child update 32', 'set reseed time', 'record parent epoch', 'child releases seed', 'secure cleanup']
            or any(row['status'] != int(k == 'success') for k, row in item['nested_reseed'].items())
            or set(item['native']) != {'cortex-a53', 'max'} or item['clock_native'] != {'native': {'cortex-a53': {'answers_sha256': '58d86872076786d445b94b9d92ba7fff12e66743b1c655370b284665554cd73c', 'cases': 20}, 'max': {'answers_sha256': '58d86872076786d445b94b9d92ba7fff12e66743b1c655370b284665554cd73c', 'cases': 20}}, 'pc': '0x4ef6c8', 'slice_sha256': 'b7674a1f8caec596c719b46958924c3c5f44086853bc273c79166a09f887ea3a'}):
        raise ValueError('native reseed selects a different client, trigger, entropy transaction or proof scope')
    for cpu in ('cortex-a53', 'max'):
        original = state['native'][cpu]['archives']
        if item['native'][cpu] != [dict(input_sha256=r['input_sha256'], **{'cached_parent_epoch': 0, 'child_additional_bytes': 0, 'child_generate_bytes': 48, 'child_generate_guard': 1, 'child_input_is_parent_returned_allocation': True, 'child_reseeds_during_draw': 1, 'instantiate_parent_seed_bytes': 48, 'observed_guard_causes': ['parent epoch'], 'parent_additional_bytes': 8, 'parent_allocation_reaches_child_update_and_cleanup': True, 'parent_reseed_seed_bytes': 32, 'parent_strength_bits': 256, 'queried_parent_epoch': 2, 'request_reseed_interval': 65536, 'reseed_status': 1, 'time_reseed_interval_seconds': 420}) for r in original]:
            raise ValueError('native reseed changes the original child/parent trace or its actual entry guard')
    return {'proof_sha256': RECEIPTS[P384_CTR_RESEED_TRANSITION], 'native_block_state': RECEIPTS[P384_CTR_BLOCK_STATE],
            'conditional_first_return': RECEIPTS[P384_CTR_FIRST_RETURN], 'result': item['result'],
            'archived_guard_causes': item['native']['max'][0]['observed_guard_causes'],
            'archived_child_reseeds': item['native']['max'][0]['child_reseeds_during_draw'], 'scope': item['scope']}


def selected_ctr_first_return(client, source, evidence):
    item = evidence[P384_CTR_FIRST_RETURN]
    parent = evidence[P384_CTR_REKEY_LAW]
    if (item['client_sha256'] != client or parent['client_sha256'] != client or item['source_revision'] != source
            or item['parents_sha256'] != {P384_CTR_REKEY_LAW: RECEIPTS[P384_CTR_REKEY_LAW]}
            or item['result'] != {'absolute_joint_source_error': '(O/T)*(n*(F+1)+n*(n-1)/2)/H', 'applies_to_first_rekey_collision_probability': False, 'events': ['supported scalar rank interval', 'waiting', 'exhaustion'], 'first_over_rows': 79228162514264337589248983039, 'hundred_zero_reserved_strict_bits': 531, 'per_row_pair_choices': 115792089237316195423570985008687907850888008097193994795213961755890752159756, 'positive_returning_horizon': [1, 100], 'total_first_rows': 39402006196394479212279040100143613804732363002753498081677580449219658047938081222151186439693469637997752137809920} or item['experiment'] != parent['experiment'] or item['scope'] != parent['scope']
            or item['strict_verus_obligations'] != 111 or item['semantic_controls'] != {'claim_a_stronger_numeric_bound': 'sharp::hundred_bits', 'make_over_range_first_draw_terminal': 'sharp::threshold_rows', 'undercount_first_over_row': 'sharp::threshold_rows'}
            or item['result']['events'] != parent['result']['source_events']
            or item['result']['per_row_pair_choices'] != parent['result']['per_row_pair_choices']
            or item['result']['first_over_rows'] != evidence[P384_CTR_BLOCK_STATE]['result']['over_range_triples']
            or item['result']['total_first_rows'] != evidence[P384_CTR_BLOCK_STATE]['result']['supported_triples']):
        raise ValueError('first-return scalar transfer changes the checked source event, support, parent or assumption')
    return {'proof_sha256': RECEIPTS[P384_CTR_FIRST_RETURN], 'keyed_experiment': RECEIPTS[P384_CTR_REKEY_LAW],
            'result': item['result'], 'scope': item['scope']}


def selected_ctr_rekey_law(client, source, evidence):
    item = evidence[P384_CTR_REKEY_LAW]
    parent = evidence[P384_CTR_BLOCK_STATE]
    if (item['client_sha256'] != client or item['source_revision'] != source
            or parent['client_sha256'] != client or parent['source_revision'] != source
            or item['parents_sha256'] != {P384_CTR_BLOCK_STATE: RECEIPTS[P384_CTR_BLOCK_STATE]}
            or item['result'] != {'conditioned_on_all_reference_output_triples': True, 'first_rekey_collision_numerator': 'n*(F+1)+n*(n-1)/2', 'horizon': 100, 'hundred_numerator': '100*F+5050', 'next_counter_block': 6, 'next_key_blocks': [4, 5], 'no_reserved_labels_strict_bits': 243, 'output_blocks': [1, 2, 3], 'per_row_pair_choices': 115792089237316195423570985008687907850888008097193994795213961755890752159756, 'reused_key_uses_installed_table': True, 'source_events': ['supported scalar rank interval', 'waiting', 'exhaustion'], 'source_score': 'two-sided additive joint-event error against sampling::mass'} or item['experiment'] != {'additional_input_bytes': 0, 'other_cipher_queries': 0, 'per_key_uniform_independent_permutation': True, 'reseeds': 0, 'reserved_labels_fixed': True, 'returning_successful_provider_and_import_only': True, 'seed': 'fixed independently of unused ideal tables', 'seed_key_fresh': True} or item['scope'] != {'conditional_uniform_scalar_on_actual_keyed_run': False, 'operator_release': False, 'real_AES_replacement': False, 'seed_quality': False, 'wall_clock_termination': False}
            or item['strict_verus_obligations'] != 104 or item['semantic_controls'] != {'assign_counter_from_block_five': 'coupling::fresh_response', 'double_count_zero_horizon': 'transfer::reference_mass', 'lose_a_first_collision': 'mass::hundred', 'omit_rekey_second_half': 'permutation::layout', 'resample_when_revisiting_key': 'coupling::reused'}
            or item['finite_permutation_test']['enumerated_full_permutations'] != 40320
            or any(item['result'][k] != parent['result'][k] for k in ('output_blocks', 'next_key_blocks', 'next_counter_block'))
            or item['result']['horizon'] != parent['result']['maximum_returning_attempts_without_uniformity']
            or item['result']['per_row_pair_choices'] != (2**128 - 3) * (2**128 - 4)):
        raise ValueError('restricted ideal cipher selects a different native state, bound, experiment or scope')
    return {'proof_sha256': RECEIPTS[P384_CTR_REKEY_LAW], 'native_block_state': RECEIPTS[P384_CTR_BLOCK_STATE],
            'result': item['result'], 'experiment': item['experiment'], 'scope': item['scope']}


def selected_ctr_block_state(client, source, evidence):
    item = evidence[P384_CTR_BLOCK_STATE]
    retained = evidence[P384_RETAINED_DRAW]
    draw = evidence[P384_PRIVATE_BLINDING]
    parents = (P384_RETAINED_DRAW, P384_PRIVATE_BLINDING)
    if (item['client_sha256'] != client or item['source_revision'] != source
            or any(evidence[p]['client_sha256'] != client for p in parents)
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['linked']['ossl_prov_drbg_generate']['sha256'] != retained['linked']['ossl_prov_drbg_generate'][2]
            or item['linked']['drbg_ctr_generate_wrapper']['pc'] != retained['private_ctr']['5'][1]
            or item['constructor']['target'] != item['linked']['drbg_ctr_generate']['pc']
            or item['constructor']['store'] != '0x4f059c' or item['constructor']['slot'] != 40
            or draw['capture']['bytes'] != 48 or retained['law']['maximum_compared'] != 99):
        raise ValueError('native CTR state selects a different client, callback, retry or parent')
    result = item['result']
    B = 2**128
    T, O = B * (B-1) * (B-2), 2**96 - 2**32 - 1
    if (result != {'accepted_scalars': 39402006196394479212279040100143613804732363002753498081677580449219658047938081222151107211530955373660162888826881, 'alphabet_blocks': 340282366920938463463374607431768211456, 'big_endian_counter_bits': 128, 'complete_exhaustion_bound_bits': 28512, 'complete_exhaustion_probability': '(O/T)^99 from draw 100', 'fixed_key_aes_injectivity_required': True, 'maximum_returning_attempts_without_uniformity': 100, 'next_counter_block': 6, 'next_key_blocks': [4, 5], 'output_blocks': [1, 2, 3], 'over_range_triples': 79228162514264337589248983039, 'positive_scalars_missing': True, 'scalar_mass_uniform_over_reachable_support_only': True, 'single_fresh_uniform_distinct_distance': '(3*B-2)/B^2', 'supported_triples': 39402006196394479212279040100143613804732363002753498081677580449219658047938081222151186439693469637997752137809920, 'unconditional_iid_48_bytes': False, 'unreachable_example': 1, 'waiting_probability': '(O/T)^n for n<=99; zero thereafter', 'zero_restart_possible_on_supported_import': False} or item['premises'] != ['Reached initialized AES-256 CTR_DRBG with no additional input, 48-byte output and separate valid live storage.', 'Old ECB and CTR contexts use the stored key; successful scoped EVP block calls implement AES and rekey the specified context.', 'The three output blocks use one injective block map for the support theorem; failure propagation uses framed native helpers.', 'Exact probabilities additionally require uniform ordered distinct triples conditional on each live prefix and complete returning imports.'] or item['scope'] != {'proves_causal_reseed_law': False, 'proves_failure_rollback': False, 'proves_operator_release': False, 'proves_real_PRP_advantage': False, 'proves_seed_quality': False, 'proves_wall_clock_termination': False}
            or (result['alphabet_blocks'], result['supported_triples'], result['over_range_triples'],
                result['accepted_scalars']) != (B, T, O, T-O)
            or item['strict_verus_obligations'] != 52 or len(item['generate_paths']) != 8
            or item['generate_paths']['one then two/df1']['calls'] !=
                ['load IV', 'CTR 16', 'load IV', 'CTR 32', 'ECB 48', 'rekey ECB', 'rekey CTR']
            or len(item['failure_paths']) != 7 or any(row['native_status'] for row in item['failure_paths'].values())
            or item['returning_provider']['0/1']['ready_state'] != 2
            or set(item['native']) != {'max', 'cortex-a53'}):
        raise ValueError('native CTR state changes block ordering, the support law or its premises')
    for cpu in ('max', 'cortex-a53'):
        rows = item['native'][cpu]
        if (rows['public_two_call_sha256'] != {'arbitrary': 'f3a00a60ee24c8e0dee5389e3cb6a4dd24bc1d8229e2317a6ce061df1480dda5', 'cross_after_one': '5def14416b8a1453ff04ff0fc1732d42e6e1ad97729195f469b1d01af1b40acc', 'cross_after_two': '409467a025cbc031a64129de542bc5e5b86ad0fa798370c5259e5e1690927bf1', 'ends_at_boundary': 'eee6be3d9efc910680b22166c841a0d1375efd43cbe1203d0bbbe848672bd29b', 'full_wrap': 'ca353a7e88f9a83c0d8237108979db2603d6076ba281da5a3af24927bcdfb471', 'upper_carry': '0ec5e91db090a230f3a6cd2d866784f4f32d8a650c74b473bc08a6d58f9e02f0', 'zero': '71a965c3d51b90f4b57867d1eec5faa38c70c4d63f7ffb55d4fd68467c692190'} or rows['archives'] !=
                [dict(input_sha256=r['input_sha256'], reached_48_byte_callback=1, key_width_bytes=32,
                      additional_input_bytes=0, rekeys=['ECB', 'CTR']) for r in retained['native'][cpu]]):
            raise ValueError('native CTR state changes the matched original callback or public state test')
    return {'proof_sha256': RECEIPTS[P384_CTR_BLOCK_STATE], 'full_alphabet_benchmark': RECEIPTS[P384_RETAINED_DRAW],
            'private_algorithm': item['constructor']['target'], 'result': result,
            'premises': item['premises'], 'scope': item['scope']}


def selected_retained_draw(client, source, evidence):
    item = evidence[P384_RETAINED_DRAW]
    draw, reserve = evidence[P384_PRIVATE_BLINDING], evidence[P384_BLINDING_RESERVE]
    parents = (P384_PRIVATE_BLINDING, P384_BLINDING_RESERVE)
    if (item['client_sha256'] != client or item['source_revision'] != source
            or any(evidence[p]['client_sha256'] != client for p in parents)
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or item['private_call'] != draw['capture']['private_call'] or item['private_call'] != '0x3ac6b0'
            or reserve['storage']['draw_destination_growth_requests'] != 0
            or item['linked']['EVP_RAND_generate'] != draw['linked_symbols']['EVP_RAND_generate']
            or item['private_ctr'] != {'10': ['0x78', '0x4ef3dc'], '15': ['0xa0', '0x4f0db4'], '5': ['0x50', '0x4f0d20'], '9': ['0x70', '0x4ef3d4']}):
        raise ValueError('retained draw selects a different client, CTR dispatch or workspace')
    law = item['law']
    if (law != {'allows_returned_failures_in_weaker_laws': True, 'alphabet_hex': '0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000', 'earliest_exhaustion_draw': 100, 'earliest_exhaustion_probability': '((D-p)/D)^99', 'equal_retained_pair_needs_only_equal_eligible_byte_mass': True, 'exhaustion_bound_all_finite_horizons': '((D-p+1)/D)^99', 'exhaustion_upper_bound_bits': 25343, 'field_hex': '0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff', 'finite_uniform_given_retention': True, 'maximum_compared': 99, 'over_range_count_hex': '0x100000000ffffffffffffffff00000001', 'waiting_bits_per_draw': 255, 'waiting_bound': '((D-p+1)/D)^n'} or law['field_hex'] != draw['field_hex'] or item['scope'] != {'proves_deployment_entropy': False, 'proves_operator_release': False, 'proves_seed_quality': False, 'proves_unconditional_provider_return': False, 'proves_wall_clock_bound': False}
            or item['strict_verus_obligations'] != 37 or item['law_premises'] != ['Uniform complete 48-byte imports conditional on each still-live prefix for the exact law.', 'Alternatively, the specified pair of original byte encodings has equal incoming mass at each eligible ordinal for retained equality.', 'Alternatively, live zero-or-over-range import mass satisfies the supplied conditional upper bound for the waiting tail.']
            or item['provider_premises'] != ['Selected CTR method slots, live framed provider context and disjoint output and stack.', 'Successful max_request lookup with maximum >=48 for the one-block route; successful provider writes all 48 bytes.'] or item['native_routes'] != {'generator failure': {'calls': ['max_request', 'generate', 'new', 'location', 'reason'], 'claims': 68, 'private_status': 0, 'steps': 122}, 'parameter failure': {'calls': ['max_request', 'new', 'location', 'reason'], 'claims': 59, 'private_status': 0, 'steps': 104}, 'success': {'calls': ['max_request', 'generate'], 'claims': 115, 'private_status': 1, 'steps': 112}, 'zero maximum': {'calls': ['max_request', 'new', 'location', 'reason'], 'claims': 61, 'private_status': 0, 'steps': 106}}
            or item['native'].keys() != {'max', 'cortex-a53'}):
        raise ValueError('retained draw changes a distribution theorem, native return or conditional law')
    for cpu in ('max', 'cortex-a53'):
        expected = [dict(input_sha256=row['input_sha256'], single_block_calls=1,
                         advertised_maximum=65536, private_ctr_receives_original_buffer=True)
                    for row in reserve['native'][cpu]]
        if item['native'][cpu] != expected:
            raise ValueError('retained draw changes an original archive provider handoff')
    return {'proof_sha256': RECEIPTS[P384_RETAINED_DRAW], 'private_call': item['private_call'],
            'full_alphabet_law_is_conditional_benchmark': True,
            'private_generate': item['linked']['ossl_prov_drbg_generate'][0], 'law': law,
            'law_premises': item['law_premises'], 'provider_premises': item['provider_premises'],
            'scope': item['scope']}


def selected_blinding_reserve(client, source, evidence):
    item = evidence[P384_BLINDING_RESERVE]
    private, batch, group = (evidence[p] for p in (P384_PRIVATE_BLINDING, P384_BATCH_AFFINE, P384_MONT_CONTEXT))
    parents = (P384_PRIVATE_BLINDING, P384_BLIND_GROWTH, P384_BLIND_STORAGE, P384_BATCH_AFFINE,
               P384_MONT_CONTEXT, P384_COMBINATION, P384_BLIND_CALLER, P384_SIGNATURE_INPUT, P384_CONTEXT_POOL)
    bound, heap, flow = item['storage'], item['native_heap'], item['source_flow']
    tables = {f'{q}/{g}': [1 << (q - 1), (1 << (q - 1)) + (1 << (g - 1))]
              for q in range(1, 5) for g in range(1, 5)}
    archive = [dict(input_sha256=digest, completed_field_calls=6, coordinate_growths=1,
                    ordinary_allocation_routes=['existing'], same_reborrowed_slots=True)
               for digest in ['7e16cc254a29b75fdf52cf4f9e3541bb10aa35975181ebcd0150a00c9cf6230f', 'd7612052ddae1f796552df4258081afac0d4a5fe50ce53a59774eb41bc90b740', '6bf5ddbd77f9308d1605c5c294cc1fe167b50f585d2db25f37969185b49018c1', '280ef4be19a41f98eb8890afab3b1becc47d55519849bc8f33c1f32d6f38a140', '8c18e59b69f5804ebfa6dc758a8b849f8772856d0781eab7992a703f37de8299', '628428b6f0d2da1a9b94a81921de10af146144e7ca2e29fb1698c740e348bd23']]
    if (item['client_sha256'] != client or item['source_revision'] != source
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(evidence[p]['client_sha256'] != client for p in parents)
            or private['wnaf']['site'] != '0x3c9998' or batch['caller']['call'] != '0x3c9880'
            or flow['generator']['Z_hex'] != '0x' + group['group_fields']['one_montgomery_hex']
            or item['linked']['ossl_ec_GFp_simple_blind_coordinates'] != private['linked_symbols']['ossl_ec_GFp_simple_blind_coordinates']):
        raise ValueError('blinding reserve selects a different group, client, generator or parent')
    if (bound != {'bytes_per_coordinate_request': 48, 'draw_destination_growth_requests': 0, 'maximum_coordinate_growth_requests': 3, 'maximum_post_draw_limb_bytes': 144, 'requests_equal_number_of_undersized_coordinates': True, 'warmed_record_words': [6, 6, 12, 0], 'warmed_relative_frame_count': 3, 'warmed_relative_record_count': 4} or item['conditional_preservation'] != {'all_six_finish': True, 'field_allocation_free_if_three_coordinate_capacities_at_least_six': True, 'no_independent_six_success_premise': True, 'outer_range_termination_required_for_a_return': True, 'point_theorem': 'BLIND_LINKED_P384', 'range_failure_preserves_original': True, 'remaining_allocation_condition': 'at each needed coordinate growth: valid available ordinary musl class-3 slot'} or item['premises'] != ['successful preceding ordinary two-row batch of finite table points; canonical field and checked arithmetic contracts', 'exclusive valid context, balanced framed helpers, positive baseline pool use <= 2^32-5, frame depth <= 2^30-4', 'valid nonwrapping stack, separated owned coordinate and scratch storage; default normal allocation and framed releases', 'per needed 48-byte malloc: single-thread path with zero allocator lock, active non-singleton class-3 group, valid available slot and intact sentinel']
            or item['proves_unconditional_heap_availability'] is not False or item['proves_operator_release'] is not False
            or flow['generator']['Z_top'] != 3 or item['normalized_reciprocal']['top'] != 3 or flow['tables'] != tables
            or any([v['generator_index'], v['table_points']] != flow['tables'][k] for k,v in flow['batch'].items())
            or set(flow['batch']) != set(flow['tables']) or set(item['retained_pool']) != {str(i) for i in range(16)}
            or any(v['reborrowed_relative_slots'] != [0,1,2,3] for v in item['retained_pool'].values())
            or (heap['request_bytes'], heap['class_index'], heap['slot_stride'], heap['ordinary_non_singleton'],
                heap['available_lowest_bit_index_cases'], heap['header_and_rotation_cases_per_index']) != (48, 3, 64, True, 32, 4)
            or heap['paths'].keys() != {f'{i}/{j}/{k}' for i in range(32) for j in range(2) for k in range(2)}
            or item['native'] != {'cortex-a53': archive, 'max': archive}):
        raise ValueError('blinding reserve changes a retained slot, heap condition, growth request or success scope')
    return {'proof_sha256': RECEIPTS[P384_BLINDING_RESERVE], 'batch_call': batch['caller']['call'],
            'blinding_call': private['wnaf']['site'], 'retained_words': bound['warmed_record_words'],
            'retained_relative_frames': bound['warmed_relative_frame_count'],
            'maximum_coordinate_growth_requests': bound['maximum_coordinate_growth_requests'],
            'maximum_post_draw_limb_bytes': bound['maximum_post_draw_limb_bytes'],
            'draw_destination_growth_requests': bound['draw_destination_growth_requests'],
            'completion': item['conditional_preservation'], 'premises': item['premises'],
            'proves_unconditional_heap_availability': False}


def selected_private_blinding(client, source, evidence):
    item = evidence[P384_PRIVATE_BLINDING]
    group, blind, growth = (evidence[p] for p in (P384_COMBINATION, P384_POINT_BLIND, P384_BLIND_GROWTH))
    parents = (P384_COMBINATION, P384_POINT_BLIND, P384_IMPORT, P384_BLIND_GROWTH, P384_SIGNATURE_INPUT)
    if (item['client_sha256'] != client or item['source_revision'] != source
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(evidence[p]['client_sha256'] != client for p in parents)
            or item['field_hex'] != group['field_hex'] or item['field_hex'] != blind['selected_prime_hex']
            or any(item['linked_symbols'][n] != blind['linked_symbols'][n] for n in
                   ('bnrand', 'bnrand_range', 'ossl_ec_GFp_simple_blind_coordinates'))):
        raise ValueError('private blinding selects different native client, field or range sites')
    capture, sampler, wnaf, storage = (item[k] for k in ('capture', 'range_step', 'wnaf', 'storage'))
    if (capture != {'bytes': 48, 'clear_call': '0x3ac820', 'import_call': '0x3ac800', 'private_call': '0x3ac6b0', 'private_mode': 2, 'range_draw_call': '0x3ac9f0', 'strength': 0} or sampler != {'below prime': {'comparison_calls': 1, 'cut': '0x3ac974', 'symbolic_claims': 8}, 'exhausted': {'comparison_calls': 0, 'cut': '0x3aca1c', 'symbolic_claims': 4}, 'failed': {'comparison_calls': 0, 'cut': '0x3ac974', 'symbolic_claims': 3}, 'over range': {'comparison_calls': 1, 'cut': '0x3ac9d4', 'symbolic_claims': 8}} or item['import_classes'] != {'grow': 49, 'null_growth': 48, 'reuse': 49}
            or item['private_draw'] != {'allocation failure': {'events': ['allocate'], 'status': 0, 'steps': 67, 'symbolic_claims': 33}, 'import failure': {'events': ['allocate', 'private', 'import', 'free'], 'status': 0, 'steps': 133, 'symbolic_claims': 101}, 'private failure': {'events': ['allocate', 'private', 'free'], 'status': 0, 'steps': 118, 'symbolic_claims': 48}, 'success': {'events': ['allocate', 'private', 'import', 'free'], 'status': 1, 'steps': 133, 'symbolic_claims': 102}} or item['private_provider'] != {'legacy': {'absent callback': {'calls': ['method', 'new error', 'error location', 'error value'], 'steps': 39, 'symbolic_claims': 28}, 'legacy bytes': {'calls': ['method'], 'steps': 29, 'symbolic_claims': 28}}, 'null': {'absent DRBG': {'calls': ['method', 'context', 'DRBG'], 'steps': 26, 'symbolic_claims': 29}, 'absent context': {'calls': ['method', 'context'], 'steps': 20, 'symbolic_claims': 24}, 'built-in DRBG': {'calls': ['method', 'context', 'DRBG'], 'steps': 32, 'symbolic_claims': 32}, 'registered provider': {'calls': ['method', 'context'], 'steps': 27, 'symbolic_claims': 29}}, 'ordinary': {'absent DRBG': {'calls': ['method', 'context', 'DRBG'], 'steps': 33, 'symbolic_claims': 29}, 'absent context': {'calls': ['method', 'context'], 'steps': 27, 'symbolic_claims': 24}, 'built-in DRBG': {'calls': ['method', 'context', 'DRBG'], 'steps': 39, 'symbolic_claims': 32}, 'registered provider': {'calls': ['method', 'context'], 'steps': 34, 'symbolic_claims': 29}}}
            or item['strict_verus_obligations'] != 12 or item['theorems'] != ['magnitude_bound', 'same_value_same_encoding', 'exact_first_return', 'choose_last', 'at_most_one_expansion', 'requested_bytes']
            or wnaf != {'nonzero_scaling': 'BLIND_LINKED_P384', 'partial_field_failure_may_return_one': True, 'range_failure': {'field_calls': 0, 'same_coordinates_and_flag': True, 'status': 1}, 'site': '0x3c9998'} or wnaf['site'] != blind['wnaf_blinding_call']
            or wnaf['nonzero_scaling'] not in blind['hol']['closed']
            or group['scope']['blinding_field_successes_required'] != 6
            or growth['budget']['maximum_sum_new_limb_bytes'] != storage['post_draw_limb_bytes']
            or storage != {'combined_maximum_limb_requests': 8, 'combined_requested_limb_bytes': 472, 'maximum_draw_limb_bytes': 48, 'maximum_draw_limb_growth_requests': 1, 'post_draw_limb_allocations': 7, 'post_draw_limb_bytes': 424, 'temporary_bytes_per_attempt': 48} or item['scope'] != {'proves_DRBG_entropy': False, 'proves_operator_release': False, 'proves_outer_termination': False, 'requires_ordinary_clear_free': True, 'requires_post_draw_storage_for_scaling': True, 'requires_private_provider_output_frame': True, 'requires_valid_borrowed_storage': True} or item['native'] != {'cortex-a53': {'archive': [{'input_sha256': '7e16cc254a29b75fdf52cf4f9e3541bb10aa35975181ebcd0150a00c9cf6230f', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': 'd7612052ddae1f796552df4258081afac0d4a5fe50ce53a59774eb41bc90b740', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '6bf5ddbd77f9308d1605c5c294cc1fe167b50f585d2db25f37969185b49018c1', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '280ef4be19a41f98eb8890afab3b1becc47d55519849bc8f33c1f32d6f38a140', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '8c18e59b69f5804ebfa6dc758a8b849f8772856d0781eab7992a703f37de8299', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '628428b6f0d2da1a9b94a81921de10af146144e7ca2e29fb1698c740e348bd23', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}], 'coordinates': {'cases': 5, 'observed_actual_import_bytes_per_case': 48, 'same_draw_satisfies_coordinate_equations': ['X*l^2', 'Y*l^3', 'Z*l']}}, 'max': {'archive': [{'input_sha256': '7e16cc254a29b75fdf52cf4f9e3541bb10aa35975181ebcd0150a00c9cf6230f', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': 'd7612052ddae1f796552df4258081afac0d4a5fe50ce53a59774eb41bc90b740', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '6bf5ddbd77f9308d1605c5c294cc1fe167b50f585d2db25f37969185b49018c1', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '280ef4be19a41f98eb8890afab3b1becc47d55519849bc8f33c1f32d6f38a140', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '8c18e59b69f5804ebfa6dc758a8b849f8772856d0781eab7992a703f37de8299', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}, {'input_sha256': '628428b6f0d2da1a9b94a81921de10af146144e7ca2e29fb1698c740e348bd23', 'private_DRBG_to_same_buffer': True, 'signature_verified': True}], 'coordinates': {'cases': 5, 'observed_actual_import_bytes_per_case': 48, 'same_draw_satisfies_coordinate_equations': ['X*l^2', 'Y*l^3', 'Z*l']}}}):
        raise ValueError('private blinding changes the source bytes, retry limit, growth bound or group condition')
    return {'proof_sha256': RECEIPTS[P384_PRIVATE_BLINDING], 'private_draw_call': capture['range_draw_call'],
            'bytes_per_draw': capture['bytes'], 'same_provider_bytes_at_import': True,
            'range_failure': wnaf['range_failure'], 'nonzero_scaling': wnaf['nonzero_scaling'],
            'partial_field_failure_may_return_one': wnaf['partial_field_failure_may_return_one'],
            'maximum_draw_limb_growth_requests': storage['maximum_draw_limb_growth_requests'],
            'maximum_draw_limb_bytes': storage['maximum_draw_limb_bytes'],
            'post_draw_limb_bytes': storage['post_draw_limb_bytes'],
            'combined_requested_limb_bytes': storage['combined_requested_limb_bytes'],
            'combined_maximum_limb_requests': storage['combined_maximum_limb_requests'],
            'scope': item['scope']}


def selected_native_point_combination(client, source, evidence):
    item, inv, scheduler, flags = (evidence[p] for p in
            (P384_COMBINATION, P384_NATIVE_CONTRACT, P384_POINT_MUL, P384_SCALAR_FLAGS))
    parents = (P384_NATIVE_CONTRACT, P384_POINT_MUL, P384_EQUATION, P384_WNAF, P384_SCALAR_FLAGS,
               P384_AFFINE_VERDICT, P384_KEY_COPY, P384_POINT_ADD, P384_POINT_DOUBLE, P384_FIELD_SUB, P384_BATCH_AFFINE,
               P384_POINT_BLIND, P384_BLIND_CALLER, P384_BLIND_STORAGE, P384_ACCUMULATOR_ERRORS)
    call, loops = item['callback'], item['schedule']
    if (item['client_sha256'] != client or item['source_revision'] != source
            or item['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or any(evidence[p]['client_sha256'] != client for p in parents)
            or call != scheduler['callback'] or call['point_mul_call'] != inv['consumer']['point_mul']
            or [call['u1_product_call'], call['u2_product_call']] != inv['consumer']['native_sites']
            or call['affine_x_call'] != '0x3cbca0' or flags['original_recoding_rows'] != item['source_rows']
            or [r['scalar'] for r in item['source_rows']] != ['u2', 'u1']):
        raise ValueError('native point combination selects different scalar inputs or output point')
    downstream = evidence[P384_AFFINE_VERDICT]
    if (item['verdict'] != downstream['bridge'] or item['field_hex'] != downstream['field_hex']
            or item['order_hex'] != inv['order_hex'] or item['order_hex'] != downstream['order_hex']
            or item['verdict']['affine_call'] != call['affine_x_call']
            or item['verdict']['comparison_call'] != '0x3cbcc8'
            or item['verdict']['callback_status'] != {'equality': 1, 'inequality': 0, 'infinity': -1}
            or [item['verdict'][k] for k in ('signature_test','success')] != ['0x3831ac','0x3831b0']
            or item['verdict_examples_sha256'] != '73495ac2b04ebf5082a7a13bd97d20b8c2c2d7f55f75876c9fc6c78ef6aa221f'):
        raise ValueError('native point combination changes the field, order or original verification status')
    if (item['hol'] != {'article_sha256': '33ad63a20cc43176cfb67686bc862d3c8f35747acb70ffbef20e950baef5d8da', 'checked_sources': 2201, 'curve_certificates_sha256': 'c3f8927ed778e290126e7caa9bca5a97ef7cdb0d9b00993b168bf1d3f4154956', 'group_prefix_sha256': 'b8784a2a84e84664ef9659e0fe93e49041496677f20552d8fa90487d7184bbf9', 'inverse_interface_sha256': 'b03c197d07dcd51120461e6e054ff12955184a2d9429b00b49f77eea084a049a', 'statements_sha256': {'NATIVE_BASIS_ADD': '5d7a709d7ed2283471f4ba06d3131f3e5a2c037c05900de9270925ec9031d1d7', 'NATIVE_BASIS_ENDPOINTS': '7713857ac9344b4614d0fe35a3bbdca15dd4c018f73c1dee7e6f814dbd225ba3', 'NATIVE_BASIS_NEG': '7435e8349999a1125cd6b5b183ec5ea56514fd9b33dfec99dbcd35dff3734d51', 'NATIVE_BOTH_RECIPROCALS': '016f03d4085231118f102c50d7683dba445039d81a93daaf371522747ac55948'}} or item['theorems'] != ['native_point_combination', 'ecdsa_point_at_affine_call', 'returned_coordinates', 'native_verified_status']
            or item['strict_verus_obligations'] != 43
            or (loops['generated_verus_sha256'], loops['row_programs_sha256'], loops['odd_table_programs_sha256']) != ('147cda0a0dc44257cab7fda22810ea38871470525197bbbd4652a39f14727de6', '817e2983a50a6d23398870cb69152b05e75360384a80f384e6b3ab87ea322fd1', '59ca0631da920ec27c86c2972310068f96eb09c862e25d30ebb414ed7d8b461f')
            or [loops['row_classes'], loops['window_pairs']] != [144, 16]
            or loops['public_row_then_generator_row'] is not True or loops['proves_per_window_slot_bounds'] is not True
            or loops['columns'] != [[['EC_POINT_dbl', '0x3c98d0']], []] or loops['finish'] != [[], [['EC_POINT_invert', '0x3c9ac4']], [['EC_POINT_set_to_infinity', '0x3c9aa0']], [['EC_POINT_set_to_infinity', '0x3c9aa0']]]
            or loops['successful_affine_args'] != ['group', 'same output point', 'caller X destination', 'null Y', 'same context']
            or item['public_examples'] != {'cortex-a53': {'cases': 17, 'infinity_cases': ['both_zero', 'cancellation'], 'results_sha256': '161db61b113f75f9e94a23e3209bab7a4335c8642f801c6dffc0eefe626a74eb'}, 'max': {'cases': 17, 'infinity_cases': ['both_zero', 'cancellation'], 'results_sha256': '161db61b113f75f9e94a23e3209bab7a4335c8642f801c6dffc0eefe626a74eb'}} or item['scope'] != {'assumes_digit_value_equations': False, 'blinding_field_successes_required': 6, 'includes_cancellation': True, 'ordinary_prime_group': True, 'preserved_projective_representation': True, 'proves_arbitrary_helper_success': False, 'proves_operator_release': False, 'proves_signed_status_for_admitted_inputs': True, 'requires_valid_live_storage': True, 'successful_framed_point_operations': True, 'uses_qualified_affine_x_arithmetic': True}):
        raise ValueError('native point combination changes a signed operation, group proof or coordinate premise')
    return {'proof_sha256': RECEIPTS[P384_COMBINATION], 'theorem': 'ecdsa_point_at_affine_call',
            'status_theorem': 'native_verified_status', 'advance_iff_finite_affine_x_mod_order_equals_r': True,
            'calculated_scalars': ['BE48(digest) * inverse_mod(order,s) mod order', 'r * inverse_mod(order,s) mod order'],
            'signed_status': item['verdict']['callback_status'], 'returned_group_element': '[u1]G + [u2]Q', 'affine_x_call': call['affine_x_call'],
            'consumes_physical_recoder_rows': True, 'slot_bounds_for_each_real_window': True,
            'includes_infinity_and_cancellation': True, 'scope': item['scope']}


def selected_native_inverse_contract(client, source, evidence):
    record = evidence[P384_NATIVE_CONTRACT]
    parents = (P384_INVERSE, P384_WINDOW, P384_MONT_CONTEXT, P384_MONT_PRODUCT, P384_MONT_ENCODE,
               P384_MONT_DECODE, P384_PRODUCTS, P384_WIDE, P384_DIGEST_LIFETIME)
    graph, consumer, proofs = record['graph'], record['consumer'], record['hol']
    if (record['client_sha256'] != client or record['source_revision'] != source
            or record['parents_sha256'] != {parent: RECEIPTS[parent] for parent in parents}
            or any(evidence[parent]['client_sha256'] != client for parent in parents)):
        raise ValueError('native order inverse selects a different client or proof parent')
    context = evidence[P384_MONT_CONTEXT]['contexts']['order']
    mod = int(record['order_hex'], 16)
    if (proofs['statements_sha256'] != {'NATIVE_INVERSE': '7d78b318255c09cba6151c3f85367af3a443c49ef544ec05f18522f54203bc14', 'NATIVE_INVERSE_RANGE': '9693b79b0f6888496fcb4a341df7ed5173c4994f571b08a38ac31fccea2a183d', 'NATIVE_REDUCED_SCALARS': 'e6699590b17d1960b0798ae4b71e2a06f4dfacef09b328dc090d71b34a1fe426'} or proofs['graph_definition_sha256'] != 'ecfc73656c0cc4ff249b1e879480f8f0a3216333a0170d3052253727e1d47ee3'
            or proofs['generated_article_sha256'] != '798cdf51fc04ee42317c4361a770652a346362bca68af705dab889d6de17a216' or proofs['hol_source_files'] != 2201
            or graph['ordered_edges_sha256'] != '371d1184c50a6550d7f3eae3ef527401767eda9ab55b1d1d17a993403e672580'
            or [graph[k] for k in ('core_calls', 'result_node', 'gathers', 'stack_mod_64')] != [486, 487, 77, [0, 16, 32, 48]]
            or mod != int(context['modulus_hex'], 16) or graph['encoding_radix_squared'] != '0x'+context['rr_hex']
            or int(graph['decode_radix_inverse'], 16) * (1 << 384) % mod != 1):
        raise ValueError('native order inverse changes the physical calculation or its kernel result')
    if (consumer['physical_inverse_top'] != 6 or consumer['significant_inverse_words'] != list(range(1, 7))
            or consumer['other_factor_words'] != list(range(7)) or consumer['product_layouts'] != 84
            or consumer['native_sites'] != evidence[P384_WIDE]['source_modular_product_call_sites']
            or consumer['native_sites'] != ['0x3cbc38', '0x3cbc54'] or consumer['point_mul'] != '0x3cbc84'
            or consumer['first_destination_aliases_inverse'] is not False or consumer['second_destination_aliases_inverse'] is not True
            or consumer['normalization_classes'] != 91
            or record['native']['cases'] != 36 or record['native']['profiles_sha256'] != {'cortex-a53': 'a52af3b555cc64d9ce9fe88cdb071fc7de2ca24947777c62a3bbe5c44daa9f2c', 'max': 'a52af3b555cc64d9ce9fe88cdb071fc7de2ca24947777c62a3bbe5c44daa9f2c'}
            or record['scope'] != {'live_disjoint_objects_except_checked_aliases': True, 'ordinary_p384_group': True, 'proves_deployment': False, 'proves_ec_point_multiplication': False, 'successful_native_arithmetic': True, 'successful_storage_preserving_helpers': True}):
        raise ValueError('native order inverse changes a scalar destination, representation or success condition')
    return {'proof_sha256': RECEIPTS[P384_NATIVE_CONTRACT], 'inverse_theorem': 'NATIVE_INVERSE',
            'scalar_theorem': 'NATIVE_REDUCED_SCALARS', 'six_word_inverse_may_have_high_zero_words': True,
            'scalar_names_at_point_multiply': ['digest * inverse mod order', 'r * inverse mod order'],
            'physical_montgomery_calls': graph['core_calls'], 'point_mul_call': consumer['point_mul'],
            'scope': record['scope']}


def selected_p384_digest_lifetime(client, evidence):
    item = evidence[P384_DIGEST_LIFETIME]
    parents = (P384_SIGNATURE_INPUT, P384_CONTEXT_POOL, P384_INVERSE, P384_WINDOW,
               P384_MONT_ENCODE, P384_MONT_DECODE, P384_MONT_PRODUCT, P384_BLIND_GROWTH,
               P384_SCALARS, P384_ORDER)
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or item['client_sha256'] != client
            or evidence[P384_SIGNATURE_INPUT]['client_sha256'] != client):
        raise ValueError('P-384 digest lifetime selects a different client or inversion')
    pool, bound = item['pool'], item['import_bound']
    routes, runs = pool['routes_by_scalar_top'], item['native_fixture']['profiles']
    short, full = routes['1..5'], routes['6']
    if ((pool['digest_slot'], pool['digest_byte_range'], pool['inverse_output_slot']) != (2, [48, 72], 1)
            or [pool[k] for k in ('initial_use', 'returned_use', 'initial_depth', 'returned_depth')] != [4, 4, 1, 1]
            or (short['slots'], short['highest_use_count'], short['maximum_frame_depth']) != ([4, 5, 5], 6, 5)
            or (full['slots'], full['highest_use_count'], full['maximum_frame_depth']) != ([4, 5], 6, 4)
            or item['extracted_routes']['window']['cores_with_stack_only_outputs'] != 486
            or [item['caller_cuts'][f'{f}/True']['stop'] for f in (0, 4)] != ['0x3a690c'] * 2
            or [item['caller_cuts'][f'{f}/False']['stop'] for f in (0, 4)] != ['0x3cbcd8'] * 2
            or [bound[k] for k in ('maximum_malloc_calls', 'maximum_requested_payload_bytes',
                                   'requires_default_allocation_and_owned_operand_frames')] != [5, 192, True]
            or set(runs) != {'cortex-a53', 'max'} or runs['max'] != runs['cortex-a53']
            or len(runs['max']['archived_signatures']) != 6 or runs['max']['public']['cases'] != 42):
        raise ValueError('P-384 digest lifetime changes a live pool slot, a write bound or the import cut')
    return {'proof_sha256': RECEIPTS[P384_DIGEST_LIFETIME], 'digest_byte_range': pool['digest_byte_range'],
            'empty_at_import_on_successful_ordinary_inversion': True, 'requires_owned_operand_frames': True,
            'maximum_active_slots': 6, 'maximum_active_frames': 5, 'qualified_import_malloc_calls': 5,
            'qualified_import_payload_bytes': 192}


def selected_p384_signature_input(client, evidence):
    item = evidence[P384_SIGNATURE_INPUT]
    parents = (P384_IMPORT, P384_CONTEXT_POOL, P384_ORDER, P384_SCALARS, P384_VERDICT)
    alloc, groups, cuts, runs = (item[k] for k in ('allocation', 'import_cases', 'caller_cuts', 'native_fixture'))
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or item['client_sha256'] != client
            or evidence[P384_CONTEXT_POOL]['client_sha256'] != client
            or item['solvers'] != ['Z3', 'Bitwuzla'] or cuts['signature_calls'] != ['0x38f6a4', '0x38f6e4']
            or (cuts['digest_entry'], cuts['digest_success_first_product'], cuts['digest_error']) !=
                ('0x3cbbe4', '0x3a7f88', '0x3cbcf4') or set(runs) != {'cortex-a53', 'max'}
            or runs['max'] != runs['cortex-a53'] or runs['max']['public_imports'] != 98
            or len(runs['max']['archived_signatures']) != 6):
        raise ValueError('P-384 signature input selects a different client, import or native replay')
    if ((alloc['maximum_malloc_calls'], alloc['maximum_requested_payload_bytes'], alloc['successful_width_combinations']) !=
            (5, 192, 49 ** 3) or [r[0] for r in groups['owned_success']] != list(range(49))
            or [r[0] for r in groups['borrowed_success']] != list(range(49))
            or [r[0] for r in groups['owned_limb_failure']] != list(range(48))
            or [r[0] for r in groups['borrowed_limb_failure']] != list(range(48))
            or any(r[4] != ['null', 'descriptor'] for r in groups['owned_limb_failure'])
            or any(r[4] for r in groups['borrowed_limb_failure'])):
        raise ValueError('P-384 signature input changes an allocation bound or descriptor ownership')
    return {'proof_sha256': RECEIPTS[P384_SIGNATURE_INPUT], 'maximum_malloc_calls': 5,
            'maximum_requested_payload_bytes': 192, 'successful_width_combinations': 49 ** 3,
            'requires_empty_borrowed_digest_at_import': True, 'digest_failure_branch': cuts['digest_error']}


def selected_p384_context_pool(client, evidence):
    item = evidence[P384_CONTEXT_POOL]
    callback, runs = item['callback'], item['native_fixture']
    parents = (P384_BLIND_GROWTH, P384_DISPATCH, P384_IMPORT)
    if (item['parents_sha256'] != {p: RECEIPTS[p] for p in parents} or item['client_sha256'] != client
            or item['linked_symbols']['BN_CTX_get']['pc'] != '0x3a2fc4' or callback['entry'] != '0x3cb998'
            or callback['continue'] != '0x3cb9e0' or callback['allocation_bytes'] != [72, 128, 400]
            or callback['scratch_offsets'] != [0, 24, 48, 72] or item['slots_per_block'] != 16
            or item['bytes_per_pool_block'] != 400 or item['maximum_pair_new_pool_blocks'] != 1
            or set(callback['paths']) != {'context', 'frame', 'pool', 'success'} or len(item['pair_classes']) != 20
            or set(runs) != {'max', 'cortex-a53'} or runs['max'] != runs['cortex-a53']
            or runs['max']['archived_signature_calls'] != 6):
        raise ValueError('P-384 scratch pool selects a different verifier, allocation or scratch pointer')
    return {'proof_sha256': RECEIPTS[P384_CONTEXT_POOL], 'callback_continue': callback['continue'],
            'scratch_offsets': callback['scratch_offsets'], 'allocation_bytes': callback['allocation_bytes'],
            'slots_per_block': 16, 'maximum_pair_new_pool_blocks': 1}


def selected_p384_equation(client, source, evidence):
    equation = evidence[P384_EQUATION]
    callback, hol = equation['callback'], equation['hol']
    verdict = evidence[P384_VERDICT]
    statuses = verdict['cases_by_point_length']['49']
    parents = (CLIENT_CERTIFICATES, COSE_SIGNATURE, P384_ACCUMULATOR_ERRORS, P384_AFFINE, P384_BATCH_AFFINE,
               P384_IMPORT, P384_WINDOW, P384_INVERSE, P384_MONT_CONTEXT, P384_ORDER, P384_POINT_ADD,
               P384_POINT_BLIND, P384_POINT_DOUBLE, P384_POINT_MUL, P384_PRODUCTS, P384_REMAINDER,
               P384_SCALAR_FLAGS, P384_VERDICT, P384_WIDE, P384_WNAF, P384_SCALARS, SHA384_PRIMITIVES)
    digest = evidence[SHA384_PRIMITIVES]
    required = {'NATIVE_BE_BOUND', 'NATIVE_ROW_STATUS', 'ECDSA_SELECTED_P384',
                'LINKED_CALLBACK_IS_EQUATION', 'LINKED_CALLBACK_P384_WITNESS'}
    if ((equation['client_sha256'], equation['source_revision']) != (client, source)
            or (digest['elf_sha256'], digest['client_source_revision']) != (client, source)
            or equation['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or (hol['stock_group'], hol['generator'], hol['cardinality']) != ('p384_group', 'G_384', 'n_384')
            or not required.issubset(hol['closed'])
            or callback['callback'] != evidence[P384_REMAINDER]['linked_symbol_bytes']['ossl_ecdsa_simple_verify_sig'][0]
            or callback['paths'] != evidence[P384_SCALARS]['symbolic_callback_paths']
            or tuple(callback[k] for k in ('equality', 'inequality', 'invalid_scalars', 'infinity')) != (1, 0, 0, -1)
            or equation['verdict'] != {'test': verdict['signature_test'], 'advance': statuses['one']['end'],
                                       'reject': statuses['negative']['end']}
            or (equation['source_digest_bytes'], equation['signature_component_bytes']) != (48, 48)
            or equation['required_completed_blinding'] != evidence[P384_POINT_BLIND]['completed_field_calls']):
        raise ValueError('conditional P-384 equation selects different arithmetic, theorem or client verdict')

    sample = evidence[COSE_SIGNATURE]['single_process_immutable_aws']
    rows = equation['historical_equations']
    for recorded in evidence[CLIENT_CERTIFICATES]['archive']['cpus'].values():
        inputs = {edge['parent'] + '/' + edge['child']:
                  (edge['child_tbs_sha256'], edge['digest_sha384'], edge['parent_key_sha256'],
                   edge['raw_signature_sha256'], edge['verifier_return']) for edge in recorded['links']}
        cose = recorded['cose']
        inputs['COSE'] = (sample['sig_structure_sha256'], cose['digest_sha384'], sample['verified_leaf_point_sha256'],
                          cose['signature_sha256'], cose['verifier_return'])
        if set(rows) != set(inputs):
            raise ValueError('historical P-384 equation misses a certificate or the COSE signature')
        for name, native in inputs.items():
            row = rows[name]
            if (tuple(row[k] for k in ('message_sha256', 'digest_sha384', 'parent_key_sha256',
                                       'signature_sha256', 'linked_verifier_return')) != native
                    or row['changed_digest_rejected'] is not True):
                raise ValueError('historical P-384 equation selects different signed bytes, key or verdict')
    return {'proof_sha256': RECEIPTS[P384_EQUATION], 'theorem': 'LINKED_CALLBACK_P384_WITNESS',
            'curve_group': hol['stock_group'], 'generator': hol['generator'],
            'requires_finite_validated_public_key': True, 'requires_native_helper_and_storage_contracts': True,
            'required_completed_blinding_operations': len(equation['required_completed_blinding']),
            'historical_signatures_checked': len(rows)}


def selected_wire_signature(client, source, evidence):
    article = evidence[P384_WIRE_EQUATION]
    imports = evidence[P384_IMPORT]
    equation = evidence[P384_EQUATION]
    copied = evidence[P384_KEY_COPY]['caller_route']
    parents = (P384_EQUATION, P384_SEC1, P384_KEY_COPY, P384_IMPORT)
    claims = {'WIRE_KEY_DECODE', 'P384_SIGNATURE_WITNESS_UNIQUE', 'ENCODED_ES384_NATIVE_ROWS',
              'RAW_ES384_REJECTS_LENGTH', 'RAW_ES384_ACCEPTS_IFF'}
    if ((article['client_sha256'], article['client_source_revision']) != (client, source)
            or article['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or article['key_getter_return'] != copied['callback_public_point']
            or article['callback_pc'] != equation['callback']['callback']
            or article['callback_cutpoints_replayed'] != equation['callback']['paths']
            or article['wire_signature_splitter'] != imports['native_functions']['p384_signature10components']
            or article['ordered_component_imports'] != imports['signature_import_calls']
            or article['hol']['stock_curve_files_sha256'] != equation['hol']['stock_curve_files_sha256']
            or not claims.issubset(article['closed'])):
        raise ValueError('wire signature theorem selects a different decoded key, signature split or callback')
    return {'proof_sha256': RECEIPTS[P384_WIRE_EQUATION], 'theorem': 'RAW_ES384_ACCEPTS_IFF',
            'signature_bytes': 2 * equation['signature_component_bytes'], 'digest_bytes': equation['source_digest_bytes'],
            'unique_decoded_signer_and_finite_signature_witness': True,
            'requires_ordinary_native_decoder_and_verifier_contracts': True}


def selected_client_signature(client, source, evidence):
    dispatch, scalars, imports, verdict = (evidence[p] for p in (P384_DISPATCH, P384_SCALARS, P384_IMPORT, P384_VERDICT))
    approval = evidence[CLIENT_APPROVAL]
    if any((p['client_sha256'], p['source_revision']) != (client, source) for p in (dispatch, scalars, imports, verdict)):
        raise ValueError('P-384 verifier selects a different trusted client')
    if (dispatch['nid'] != 715 or dispatch['default_object_premises'] != 'sat'
            or dispatch['dispatch_queries']['joined_default_callbacks_and_frame'] != 'unsat'
            or scalars['symbolic_callback_paths'] != imports['callback_paths'] or scalars['symbolic_callback_paths'] != 33
            or scalars['inputs']['proof/client-p384/dispatch.py'] != dispatch['inputs']['proof/client-p384/dispatch.py']
            or verdict['inputs_sha256']['proof/client-p384/dispatch.py'] != dispatch['inputs']['proof/client-p384/dispatch.py']):
        raise ValueError('P-384 dispatch, curve or arithmetic callback differs')
    parents = (P384_DISPATCH, P384_SCALARS)
    if (any(imports['inputs_sha256'][p] != RECEIPTS[p] for p in parents)
            or imports['signature_import_calls'] != ['0x38f6a4', '0x38f6e4']
            or imports['rust_import_call'] != '0x3910e0' or imports['digest_import_call'] != '0x3cbbf0'
            or imports['leading_zero_partition_unsat'] is not True
            or imports['satisfiable_domains_with_unsat_negated_conclusions'] != {'grow': 49, 'new': 49, 'reuse': 49}):
        raise ValueError('P-384 scalar or digest import differs')
    encodings = verdict['cases_by_point_length']
    reject = approval['checked_result']['verdicts']['signature_rejected']['endpoint']
    expected = dict.fromkeys(('other_nonnegative', 'negative', 'wrong_signature_length',
                              'point_at_infinity', 'point_off_curve', 'failed_key_check'), reject)
    expected.update(one='0x3831b0', negative_allocation_failure='0x570c04')
    if (verdict['parents_sha256'] != {p: RECEIPTS[p] for p in (*parents, CLIENT_APPROVAL)}
            or verdict['inputs_sha256']['proof/client-approval/layout.json'] != approval['source_sha256']['proof/client-approval/layout.json']
            or (verdict['signature_call'], verdict['signature_test']) != ('0x3831a8', '0x3831ac')
            or set(encodings) != {'49', '97'} or reject != '0x383440'
            or any({name: path['end'] for name, path in cases.items()} != expected
                   or cases['one']['setup_calls'].count('BN_bin2bn') != 2 or cases['one']['calls'][0] != 'ECDSA_do_verify'
                   for cases in encodings.values())):
        raise ValueError('P-384 result selects different signature bytes or client decision')
    order, remainder = evidence[P384_ORDER], evidence[P384_REMAINDER]
    width = order['bn_num_bits']
    if ((order['client_sha256'], order['revision']) != (client, source)
            or order['triton_sha256'] != verdict['triton_sha256']
            or order['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or order['selected_order_hex'] != 'ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973'
            or order['constructor']['curve_nid'] != dispatch['nid'] or order['duplicate']['group_order_slot'] != 16
            or width['result_bits'] != 384 or width['valid_capacity_limbs'] != [6, 2**31 - 1]
            or order['callback']['input_bytes'] * 8 != width['result_bits']
            or order['callback']['import_call'] != imports['digest_import_call']):
        raise ValueError('P-384 order origin, width or digest handling differs')
    if ((remainder['client_sha256'], remainder['source_revision']) != (client, source)
            or remainder['parent_scalar_evidence_sha256'] != RECEIPTS[P384_SCALARS]
            or remainder['linked_symbol_bytes']['ossl_ecdsa_simple_verify_sig'][2] != order['routine_sha256']['ossl_ecdsa_simple_verify_sig']
            or remainder['universal_success_queries'] != {'callback_distinct': 18, 'api_in_place': 18}
            or remainder['euclidean_integer_checks'] != 1 or remainder['ccmp_predicate_outcomes_checked'] != 2
            or remainder['narrow_classes_proving_ccmp_fallback_unreachable'] != 3):
        raise ValueError('P-384 final coordinate reduction selects a different callback or destination')
    cose = evidence[COSE_SIGNATURE]
    sample = cose['single_process_immutable_aws']
    archive = evidence[HISTORICAL_OFFER]['archived_aws']
    root = 'tee/nitro/aws-root.der'
    old_hash = evidence[SHA384]
    if (cose['pinned_linux_arm64_sha256'] != client or old_hash['elf_sha256'] != client
            or old_hash['native_one_update_digest_proved'] is not True
            or any(cose['parents_sha256'][p] != RECEIPTS[p] for p in (*parents, SHA384, CLIENT_APPROVAL, HISTORICAL_OFFER))
            or cose['inputs_sha256'][root] != archive['embedded_root_sha256']
            or cose['inputs_sha256']['tee/nitro/src/verify.rs'] != verdict['inputs_sha256']['tee/nitro/src/verify.rs']
            or sample['document_sha256'] != archive['document_sha256']
            or sample['linked_symbols']['verify_signature']['sha256'] != verdict['verification_method_sha256']
            or sample['original_sig_structure_bytes'] != 4309 or len(bytes.fromhex(sample['digest_passed_to_p384'])) != 48
            or sample['path_verification_unix_seconds'] != archive['verification_unix_seconds']
            or archive['original_cose_signature'] is not True or archive['service_claims_accepted'] is not False
            or (sample['bundle_certificates_including_root'], sample['separate_leaf_certificates'], sample['total_der_certificates']) != (4, 1, 5)
            or sample['embedded_trust_root_and_first_bundle_der_sha256'] != approval['checked_result']['root_der_sha256']
            or set(sample['complete_public_output_sha256']) != {'max', 'cortex-a53'}
            or len(set(sample['complete_public_output_sha256'].values())) != 1):
        raise ValueError('COSE signature evidence selects a different root, document, signed message or verdict')
    caller = evidence[P384_CALLER_WIDTH]
    if (caller['client_sha256'] != client or caller['parent_evidence_sha256'] != RECEIPTS[CLIENT_APPROVAL]
            or caller['parent_source_sha256'] != approval['source_sha256']['proof/client-approval/approval.py']
            or (caller['signature_call'], caller['callee'], caller['return'])
            != (verdict['signature_call'], sample['linked_symbols']['verify_signature']['pc'], verdict['signature_test'])
            or set(caller['widths']) != set(encodings)):
        raise ValueError('P-384 caller selects a different key width or verifier')
    for row in caller['widths'].values():
        for scenario in ('approve', 'signature_rejected'):
            path, parent = row['cases'][scenario], approval['checked_result']['verdicts'][scenario]
            if any(path[k] != parent[k] for k in ('endpoint', 'instruction_trace_sha256')):
                raise ValueError('P-384 caller selects a different offer decision')
    return {'client_elf_sha256': client, 'client_source_revision': source, 'curve': 'secp384r1',
            'proof_sha256': {p: RECEIPTS[p] for p in (*parents, P384_IMPORT, P384_ORDER, P384_REMAINDER, P384_VERDICT, P384_CALLER_WIDTH, COSE_SIGNATURE, SHA384)},
            'callback_paths': scalars['symbolic_callback_paths'], 'signature_call': verdict['signature_call'],
            'point_encodings_bytes': sorted(map(int, encodings)), 'group_order_bits': width['result_bits'], 'digest_bytes': order['callback']['input_bytes'],
            'client_reaches_next_policy_check_on_status': 1, 'client_rejects_at': reject,
            'historical_replay': {'document_sha256': sample['document_sha256'], 'unix_seconds': sample['path_verification_unix_seconds'],
                                  'signed_message_bytes': sample['original_sig_structure_bytes'],
                                  'signed_message_sha256': sample['sig_structure_sha256'],
                                  'original_signature_verified': True, 'service_claims_accepted': False},
            'arithmetic': selected_signature_helpers(client, source, evidence),
            'certificate_links': selected_certificate_links(client, evidence),
            'sha384_caller': selected_signature_hash(client, evidence),
            'conditional_numerical_equation': selected_p384_equation(client, source, evidence),
            'native_scratch_pool': selected_p384_context_pool(client, evidence),
            'signature_input_allocation': selected_p384_signature_input(client, evidence),
            'digest_scratch_lifetime': selected_p384_digest_lifetime(client, evidence),
            'native_order_inverse_and_scalars': selected_native_inverse_contract(client, source, evidence),
            'native_affine_and_verdict': selected_affine_verdict(client, source, evidence),
            'native_point_combination': selected_native_point_combination(client, source, evidence),
            'native_private_coordinate_blinding': selected_private_blinding(client, source, evidence),
            'reached_blinding_workspace': selected_blinding_reserve(client, source, evidence),
            'private_retained_draw': selected_retained_draw(client, source, evidence),
            'native_ctr_block_state': selected_ctr_block_state(client, source, evidence),
            'restricted_ideal_cipher': selected_ctr_rekey_law(client, source, evidence),
            'first_return_scalar_law': selected_ctr_first_return(client, source, evidence),
            'native_ctr_reseed_transition': selected_ctr_reseed_transition(client, source, evidence),
            'post_reseed_scalar_law': selected_ctr_post_reseed(client, source, evidence),
            'physical_reseed_aes256': selected_reseed_aes_physical(client, source, evidence),
            'native_drbg_ctr_stream': selected_drbg_ctr_stream(client, source, evidence),
            'post_reseed_scalar_continuity': selected_reseed_scalar_continuity(client, source, evidence),
            'native_ctr_instantiation': selected_ctr_instantiation(client, source, evidence),
            'native_ctr_parent_seed': selected_ctr_parent_seed(client, source, evidence),
            'native_ctr_primary_source': selected_ctr_primary_source(client, source, evidence),
            'native_ctr_device_fallback': selected_ctr_device_fallback(client, source, evidence),
            'signer_public_key': selected_signer_key(client, source, evidence),
            'conditional_wire_signature': selected_wire_signature(client, source, evidence),
            'offer_signing_history': selected_offer_signing_history(client, evidence),
            'complete_native_ecdsa_proved': False}


def selected_constructor_caller(name, service, evidence):
    caller, transfer = evidence[RESPONDER_CALLER_SEPARATION], evidence[SERVICE_CONSTRUCTOR_PROFILE_TRANSFER]
    parents = (SERVICE_CONSTRUCTOR_PROFILE_TRANSFER, FRAMED_OWNER, RESPONDER_OWNER, ACCEPTED_SOCKET)
    cfg = caller['caller_cfg']
    statements = caller['statement_sha256']
    if (caller['parents_sha256'] != {p: RECEIPTS[p] for p in parents}
            or caller['profiles'][name]['release'] != service
            or caller['profiles'][name]['stripped'] != transfer['profiles'][name]['stripped']['sha256']
            or set(statements) != {'CALLER_STACK_IMAGE_SEPARATION', 'CALLER_NATIVE_CONSTRUCTOR_ARGUMENTS',
                                   'CALLER_REACHED_OVERLAY_RETURN'} or caller['active_stack_frame_bytes'] != 3312
            or caller['stack_relative_reads'] != [[104, 32], [960, 32], [1208, 8], [1224, 8], [1232, 8], [1240, 8]]
            or (cfg['constructor_call'], cfg['return_address']) != ('0xb0e720', '0xb0e724')
            or caller['model_sha256'] != transfer['model_sha256']
            or caller['checked_parent_statements'] != transfer['statement_sha256']):
        raise ValueError('constructor caller selects a different image, proof or stack frame')
    return {'proof_sha256': RECEIPTS[RESPONDER_CALLER_SEPARATION], 'theorem': 'CALLER_REACHED_OVERLAY_RETURN',
            'constructor_call': cfg['constructor_call'], 'return_address': cfg['return_address'],
            'requires_active_stack_and_elf_mapping_ownership': True}


def selected_service_constructor_return(name, service, evidence):
    transfer = evidence[SERVICE_CONSTRUCTOR_PROFILE_TRANSFER]
    original = evidence[CONSTRUCTOR]
    parent = transfer['parent']
    theorem = 'CANDIDATE_RESPONDER_VERIFIED_INITIAL_STATE'
    profiles = transfer['profiles']
    baseline = profiles['original']['release']
    selected = profiles[name]['release']
    statements = transfer['statement_sha256']
    exported = ('SERVICE_CONSTRUCTOR_OVERLAY_ENTRY', 'SERVICE_CONSTRUCTOR_OVERLAY_RETURN')
    dynamic = [['binding', 32], ['private', 32]] + [
        [f'word_add receiver (word {offset})', 8] for offset in (8, 24, 32, 40)]
    if (transfer['parents_sha256'].get(CONSTRUCTOR) != RECEIPTS[CONSTRUCTOR]
            or parent['receipt_path'] != CONSTRUCTOR or parent['receipt_sha256'] != RECEIPTS[CONSTRUCTOR]
            or parent['statement'] != theorem or parent['statement_sha256'] != original['statement_sha256'][theorem]
            or parent['joint_kernel_log_sha256'] != original['joint_kernel_log_sha256']
            or parent['joint_source_inventory_sha256'] != original['joint_source_inventory_sha256']
            or transfer['scope'] != 'service-constructor-image-overlay-to-successful-return'
            or sorted(transfer['runtime_byte_reads']) != sorted(dynamic)
            or baseline['sha256'] != original['elf_sha256'] or selected['sha256'] != service
            or set(statements) != {*exported, 'SERVICE_CONSTRUCTOR_BINDING_ALIAS_CONTROL'}
            or any(row['constructor_fixed_binding_sha256'] != baseline['constructor_fixed_binding_sha256']
                   for profile in profiles.values() for row in profile.values())
            or (name == 'framed' and selected['sha256'] != evidence[FRAMED_OWNER]['service_elf'])):
        raise ValueError('service constructor return selects a different theorem, profile or fixed machine input')
    result = {'service_sha256': service, 'statement': theorem, 'statement_sha256': parent['statement_sha256'],
              'proof_sha256': RECEIPTS[CONSTRUCTOR], 'scope': 'original qualified constructor entry to return'}
    if name == 'framed':
        result.update(proof_sha256=RECEIPTS[SERVICE_CONSTRUCTOR_PROFILE_TRANSFER],
                      scope='framed qualified constructor entry to return',
                      requires_separation_of_six_dynamic_entry_reads=True,
                      entry_and_return_statements_sha256={key: statements[key] for key in exported})
    result['reached_caller'] = selected_constructor_caller(name, service, evidence)
    return result


def selected_eif_bootstrap_profile(evidence):
    item = evidence[EIF_BOOTSTRAP_IDENTITY]
    stream = evidence[EIF_MEASUREMENT_STREAM]
    published = item['published_aarch64_blobs']
    components = item['components']
    scope = item['scope']
    if (item['schema'] != 'nitro-eif-bootstrap-identity-v1'
            or item['parents_sha256'] != {EIF_MEASUREMENT_STREAM: RECEIPTS[EIF_MEASUREMENT_STREAM]}
            or not all(item['inputs_sha256'].get(p) == h for p, h in stream['inputs_sha256'].items())
            or item['tools_sha256'] != stream['tools_sha256']
            or item['upstream_commit'] != '536dca352e130e23bb39b6227753c91ad702048d'
            or set(published) != {'Image', 'cmdline', 'init', 'nsm.ko'}
            or set(components) != {'kernel', 'cmdline', 'init', 'nsm.ko'}
            or scope['normalized_archive_members'] is not True or scope['requires_signed_release_validation'] is not True
            or scope['deployed_image_selected'] is not False or scope['kernel_execution_observed'] is not False):
        raise ValueError('different EIF bootstrap profile or proof scope')
    for raw, selected in (('Image', 'kernel'), ('init', 'init'), ('nsm.ko', 'nsm.ko')):
        if components[selected] != {k: published[raw][k] for k in ('bytes', 'sha256')}:
            raise ValueError('bootstrap component differs from the published file: ' + raw)
    command = item['command_line'].encode('ascii')
    if (components['cmdline'] != eif_payloads.record(command)
            or eif_payloads.record(command + b'\n')
            != {k: published['cmdline'][k] for k in ('bytes', 'sha256')}):
        raise ValueError('different bootstrap command line')
    return {'proof_sha256': RECEIPTS[EIF_BOOTSTRAP_IDENTITY], 'upstream_commit': item['upstream_commit'],
            'components': components, 'command_line': item['command_line']}


def selected_eif_measurement_stream(evidence):
    receipt = evidence[EIF_MEASUREMENT_STREAM]
    sources = ('tee/release/eif_measurements.py', 'tee/release/eif_payloads.py')
    scope = receipt['scope']
    if (receipt['schema'] != 'eif-measurement-stream-v1' or receipt['theorem'] != 'signed_measurements'
            or receipt['inputs_sha256'] != {path: gate.digest(gate.ROOT / path) for path in sources}
            or scope['inputs'] != ['whole EIF', 'CRC excluding stored CRC', 'PCR0', 'PCR1', 'PCR2']
            or scope['format'] != 'aarch64 EIF v4' or scope['all_finite_partitions'] is not True
            or scope['hash_and_io_contracts'] is not True
            or scope['deployment_artifact_verified'] is not False or scope['hardware_measurement_observed'] is not False):
        raise ValueError('EIF measurement stream proof differs from this reader or its scope')
    return {'proof_sha256': RECEIPTS[EIF_MEASUREMENT_STREAM], 'theorem': receipt['theorem'],
            'format': scope['format'], 'inputs': scope['inputs'], 'all_finite_partitions': True}


def selected_profile(name):
    def read(path, expected):
        raw = (gate.ROOT / path).read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError(f'local qualification evidence changed: {path}')
        return json.loads(raw)

    selected_hashes = RECEIPTS.copy()
    for path in ((RESPONDER_OWNER,) if name == 'framed' else (FRAMED_OWNER,)):
        del selected_hashes[path]
    reference_hashes = {}
    if name == 'framed':
        reference_hashes = {p: selected_hashes.pop(p) for p in (CONSTRUCTOR, INTEGRATION)}
    evidence = {path: read(path, sha) for path, sha in (selected_hashes | reference_hashes).items()}
    application, finished, seal, opening = (evidence[k] for k in (APPLICATION, FINISHED, TRANSPORT, TRANSPORT_OPEN))
    service = application['images'][name]['elf_sha256']
    if (any(service != record['images'][name]['elf_sha256'] for record in (seal, opening))
            or service not in {row['elf_sha256'] for row in finished['images']}
            or seal['source_inputs_sha256'][APPLICATION] != RECEIPTS[APPLICATION]
            or seal['verified_finished_channel_report_sha256'] != RECEIPTS[FINISHED]
            or opening['source_inputs_sha256'][TRANSPORT] != RECEIPTS[TRANSPORT]):
        raise ValueError('service evidence selects different images or channel proof')
    transport_open = selected_transport_open(name, service, evidence)
    nsm_request = selected_nsm_request(name, service, evidence[NSM_REQUEST])
    nsm_request['failed_issuance'] = selected_failed_nsm_issuance(name, service, evidence)
    nsm_request['returned_device_response'] = selected_nsm_returned_response(name, service, evidence)
    bootstrap, harden, lifecycle = (evidence[k] for k in (BOOTSTRAP, HARDEN, LIFECYCLE))
    if (bootstrap['images'][name]['elf_sha256'] != service
            or harden['images'][name]['elf_sha256'] != service or lifecycle['elf_sha256'][name] != service
            or bootstrap['predecessors_sha256'] != {HARDEN: RECEIPTS[HARDEN], LIFECYCLE: RECEIPTS[LIFECYCLE]}
            or any(bootstrap['common'][symbol] != lifecycle['each_image']['symbols'][symbol]
                   for symbol in ('harden', 'controller'))
            or bootstrap['common']['harden']['sha256'] != harden['linked_code_sha256']['harden']
            or any(harden['repository_inputs'][path] != lifecycle['sources'][path]
                   for path in ('tee/boundary/src/lifecycle.rs', 'tee/nitro/src/bin/service.rs'))):
        raise ValueError('bootstrap and lifecycle proofs select different service or hardening inputs')

    accepted_socket = selected_accepted_socket(name, service, evidence)
    worker_teardown = selected_worker_teardown(name, service, evidence)
    worker_teardown['bootstrap_pid1_supervision'] = selected_bootstrap_pid1_supervision(name, service, evidence)
    worker_teardown['retired_decoder_stack'] = selected_retired_decoder_boundary(name, service, evidence)
    worker_teardown['retired_stack_during_response_io'] = selected_retired_decoder_response_write(name, service, evidence)
    worker_teardown['retired_stack_during_reset_and_drop'] = selected_decoder_return_lifetime(name, service, evidence)
    worker_teardown['receipt_decision_to_connected_close'] = selected_worker_lifetime_continuation(name, service, evidence)
    worker_teardown['conditional_cancellation_lifetime'] = selected_cancelled_worker_lifetime(name, service, evidence)
    worker_teardown['conditional_guest_worker_exit'] = selected_guest_worker_exit_mm(name, service, evidence)
    worker_teardown['conditional_guest_worker_present_pte'] = selected_guest_worker_present_pte(name, service, evidence)
    worker_teardown['conditional_guest_worker_context_switch'] = selected_guest_worker_context_switch(name, service, evidence)
    worker_teardown['conditional_guest_worker_anonymous_pte'] = selected_guest_worker_anonymous_pte(name, service, evidence)
    worker_teardown['conditional_guest_worker_page_release'] = selected_guest_worker_page_release(name, service, evidence)
    worker_teardown['conditional_retired_epoch_handoff'] = selected_retired_epoch_handoff(name, service, evidence)
    worker_teardown['conditional_interleaved_epoch_custody'] = selected_interleaved_epoch_custody(name, service, evidence)
    worker_teardown['conditional_public_return_word_at_cancel_exit'] = selected_public_return_word(name, service, evidence)
    worker_teardown['conditional_reused_frame_clear'] = selected_reused_frame_clear(name, service, evidence)
    worker_teardown['conditional_completed_cpu_epoch_invalidation'] = selected_completed_cpu_epoch_invalidation(name, service, evidence)
    worker_teardown['conditional_stopped_enclave_epoch_custody'] = selected_stopped_enclave_epoch_custody(name, service, evidence)
    worker_teardown['conditional_retired_byte_custody'] = selected_retired_byte_custody(name, service, evidence)
    worker_teardown['conditional_retired_interval_coverage'] = selected_retired_interval_coverage(name, service, evidence)
    worker_teardown['conditional_retired_frame_translations'] = selected_retired_frame_translations(
        worker_teardown['conditional_guest_worker_context_switch'], evidence)

    predecessor = evidence[CLIENT_RECEIPT]['predecessor']
    if (predecessor['path'] != APPLICATION or predecessor['sha256'] != RECEIPTS[APPLICATION]
            or predecessor['images'][name] != service):
        raise ValueError('client receipt theorem selects a different native application')
    client = evidence[SHA384]['elf_sha256']
    source = evidence[SHA384]['client_source_revision']
    if any((r['elf_sha256'], r['selected_client_source']) != (client, source)
           for r in (evidence[HKDF], evidence[X25519], evidence[WRITER], evidence[STANDARD_WRITER])):
        raise ValueError('client proof selections differ')
    # Both client selections use the service proof as a numerical RFC reference.
    # The legacy pair of direct receipts names the original ELF. The framed
    # constructor return is recorded separately from honest-peer agreement.
    service_handshake = {}
    if name == 'original':
        constructor, agreement = evidence[CONSTRUCTOR], evidence[AGREEMENT]
        if (service != constructor['elf_sha256'] or service != agreement['elf_sha256']
                or constructor['joint_kernel_log_sha256'] != agreement['joint_kernel_log_sha256']
                or constructor['baseline_receipt_sha256'] != agreement['baseline_receipt_sha256']):
            raise ValueError('service constructor and agreement select different images or kernel proofs')
        service_handshake = {key: selected_hashes[key] for key in (CONSTRUCTOR, AGREEMENT)}

    standard = evidence[STANDARD_WRITER]
    if (standard['native_return_evidence_sha256'] != RECEIPTS[WRITER]
            or standard['service_reference_evidence_sha256'] != RECEIPTS[AGREEMENT]):
        raise ValueError('standard client writer refers to different native or reference proofs')

    second, owner = selected_handshake_keys(name, service, client, evidence, transport_open)

    inputs = application['inputs_sha256']
    model = read(QWEN, inputs[QWEN])
    evidence[QWEN] = model
    loader = evidence[OWNED_LOADER]
    if (loader['images'][name]['elf_sha256'] != service or loader['model'] != model['packed_weights']
            or loader['model_record_sha256'] != inputs[QWEN]
            or loader['application_result_sha256'] != RECEIPTS[APPLICATION]):
        raise ValueError('model loader proof selects a different service, checkpoint or application')
    digest = evidence[NUMERICAL_SHA]
    applied = evidence[LOADER_SHA]
    caller = applied['images'][name]
    provider_role = 'candidate' if name == 'original' else 'framed'
    provider = digest['vectors'][provider_role]
    theorem = 'OWNED_LOADER_PRODUCTION_RESULT'
    model_bytes, model_digest = model['packed_weights']['bytes'], model['packed_weights']['sha256']
    bound_statements = {
        'accept_statement': 'OWNED_LOADER_SHA256_ACCEPT',
        'policy_decision_statement': 'OWNED_LOADER_SHA256_POLICY_DECISION',
        'release_checkpoint_statement': 'OWNED_LOADER_RELEASE_CHECKPOINT',
    }
    if (any(hashlib.sha256(applied[field].encode()).hexdigest() != applied['closed_theorems_sha256'][export]
            for field, export in bound_statements.items())
            or applied['owned_loader_receipt_sha256'] != selected_hashes[OWNED_LOADER]
            or applied['sha256_receipt_sha256'] != selected_hashes[NUMERICAL_SHA]
            or applied['sha256_provider_theorem_sha256'] != digest['closed_theorems_sha256'][theorem]
            or applied['loader_body_sha256'] != loader['linked_code_sha256']['artifact_load']
            or caller['loader_static_sha256'] != loader['images'][name]['full_static_report_sha256']
            or caller['provider_role'] != provider_role or caller['service_sha256'] != service
            or provider['elf_sha256'] != service or provider['production_bytes'] != model_bytes
            or provider['production_sha256'] != model_digest or applied['production_model'] != model['packed_weights']
            or caller['approved_digest_le_word'] != hex(int.from_bytes(bytes.fromhex(model_digest), 'little'))
            or applied['call']['bl_pc'] != '0xb0bb88' or applied['call']['sha_entry_pc'] != '0xb07e10'
            or applied['call']['sha_return_pc'] != '0xb0bb8c' or applied['call']['accepted_pc'] != '0xb0bd90'
            or applied['call']['mismatch_clear_pc'] != '0xb0bdd4' or applied['call']['sha_iv_addr'] != '0x202d18'
            or applied['call']['sha_iv_loaded_hex'] != '67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b'):
        raise ValueError('numerical model loader proof selects a different caller, callee, return or checkpoint')
    tables = {f'models/tokenizer/{key}.bin': inputs[f'models/tokenizer/{key}.bin']
              for key in gate.TOKENIZER_TABLES}
    paired = selected_paired_sessions(name, service, client, model, evidence)
    return {'model_loader_sha256': applied['closed_theorems_sha256'], 'service_sha256': service, 'client_sha256': client, 'model': model['packed_weights'],
            'public_case': {k: model[k] for k in ('prompt', 'token_limit', 'completed_response')},
            'tokenizer_sha256': model['tokenizer_sha256'], 'tokenizer_files': tables,
            'service_transport_open': transport_open, 'service_nsm_request': nsm_request,
            'attestation_document_to_client': selected_document(name, service, client, source, evidence),
            'eif_measurement_stream': selected_eif_measurement_stream(evidence),
            'eif_bootstrap_profile': selected_eif_bootstrap_profile(evidence),
            'ordinary_worker_teardown': worker_teardown,
            'client_signature_verification': selected_client_signature(client, source, evidence),
            'same_client_session': selected_client_session(name, service, client, evidence),
            'client_second_flight_tag': selected_client_tag(client, evidence),
            'client_second_flight': second, 'service_first_request_key_origin': owner,
            'first_flight_stream': selected_first_flight(name, service, client, evidence),
            'application_receipt_verdict': selected_application_receipt(name, service, client, evidence),
            'native_transport_handoff': selected_native_transport_handoff(name, service, client, model['packed_weights'], evidence),
            'paired_native_sessions': paired,
            'conditional_application_evidence': selected_conditional_evidence(name, paired, evidence),
            'service_accepted_socket': accepted_socket,
            'service_constructor_and_agreement_sha256': service_handshake,
            'service_constructor_return': selected_service_constructor_return(name, service, evidence),
            'evidence_sha256': selected_hashes | {QWEN: inputs[QWEN]}}


def signed_json_snapshot(directory, artifacts, name):
    # Parse the exact signed bytes, including when the directory can change between reads.
    raw = (directory / name).read_bytes()
    if artifacts[name] != {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}:
        raise ValueError(f'signed artifact changed: {name}')

    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError(f'duplicate field in {name}')
        return result

    if name in ('image/deployment.json', 'client-policy.json'):
        if len(raw) > 16384:
            raise ValueError(f'{name} exceeds the native 16 KiB configuration limit')
        return json.loads(raw.decode('utf-8'), object_pairs_hook=unique), raw
    return json.loads(raw, object_pairs_hook=unique), raw


def signed_json(directory, artifacts, name):
    return signed_json_snapshot(directory, artifacts, name)[0]


def copy_trusted_client(source, destination, selection):
    shutil.copyfile(source, destination)
    if gate.record(destination) != selection['trusted_client']:
        raise ValueError('trusted client changed before the live check')
    destination.chmod(0o500)


def observe_session(directory, trusted_client, selection, case, relay):
    # Both source paths can change after the package has been validated. Run
    # only copies whose exact contents match that validation.
    with tempfile.TemporaryDirectory(prefix='zdr-live-client-') as tmp:
        client, policy = Path(tmp) / 'nitro-client', Path(tmp) / 'client-policy.json'
        copy_trusted_client(trusted_client, client, selection)
        with (directory / 'client-policy.json').open('rb') as source:
            raw = source.read(16385)
        if len(raw) > 16384 or hashlib.sha256(raw).hexdigest() != selection['client_policy_sha256']:
            raise ValueError('signed client policy changed before the live check')
        policy.write_bytes(raw)
        started = datetime.now(timezone.utc).isoformat()
        try:
            session = subprocess.run([client, policy, relay, str(case['token_limit'])],
                                     input=case['prompt'].encode(), capture_output=True, timeout=3600)
        except subprocess.TimeoutExpired as error:
            raise ValueError('trusted-client session timed out') from error
        if session.returncode != 0:
            raise ValueError(f'trusted-client session failed (exit {session.returncode})')
        if session.stdout != case['completed_response'].encode():
            raise ValueError('trusted-client output differs from the qualified public response')
        return {'relay': relay, 'started_utc': started, 'finished_utc': datetime.now(timezone.utc).isoformat(),
                **case, 'scope': 'One completed request observed on the trusted client host.'}


def matched_bootstrap_supervision(teardown, measurements, signed_service):
    supervision = teardown['bootstrap_pid1_supervision']
    init = measurements['bootstrap_components']['init']
    payloads = measurements['customer_ramdisk_files']
    if (init['sha256'] != supervision['init_sha256']
            or teardown['service_sha256'] != signed_service['sha256']
            or payloads['rootfs/service'] != signed_service
            or payloads['cmd'] != eif_payloads.record(eif_payloads.COMMAND)):
        raise ValueError('measured bootstrap and command differ from the selected PID1 or service')
    stopped = teardown['conditional_stopped_enclave_epoch_custody']
    if (stopped['proof_sha256'] != RECEIPTS[STOPPED_ENCLAVE_EPOCH_CUSTODY]
            or stopped['init_sha256'] != init['sha256'] or stopped['service_sha256'] != signed_service['sha256']
            or gate.canonical(stopped['scope']) != gate.canonical(STOPPED_ENCLAVE_SCOPE)):
        raise ValueError('stopped enclave custody differs from measured bootstrap or signed service')
    # The measured binding refers to the proof already selected under ordinary_worker_teardown.
    measured_custody = stopped.copy()
    measured_custody['custody_proof_sha256'] = measured_custody.pop('proof_sha256')
    return {'init': init, 'signed_service': signed_service,
            'conditional_stopped_enclave_epoch_custody': measured_custody,
            'supervision_proof_sha256': supervision['proof_sha256'],
            'max_pid1_fork_calls': supervision['max_pid1_fork_calls'],
            'linux_reboot_command': supervision['linux_reboot_command'],
            'kernel_restart_outcome': None, 'physical_disposal': None}


def matched_worker_exit(teardown, measurements, signed_service):
    route = teardown['conditional_guest_worker_exit']
    page = teardown['conditional_guest_worker_present_pte']
    if (page['previous_proof_sha256'] != route['proof_sha256']
            or page['service_sha256'] != route['service_sha256'] or page['kernel_sha256'] != route['kernel_sha256']):
        raise ValueError('resident page proof differs from its worker exit proof')
    switch = teardown['conditional_guest_worker_context_switch']
    if (switch['previous_proof_sha256'] != page['proof_sha256']
            or switch['service_sha256'] != page['service_sha256'] or switch['kernel_sha256'] != page['kernel_sha256']):
        raise ValueError('context switch proof differs from its resident page proof')
    kernel = measurements['bootstrap_components']['kernel']
    if (kernel['sha256'] != route['kernel_sha256']
            or signed_service['sha256'] != route['service_sha256']
            or measurements['customer_ramdisk_files']['rootfs/service'] != signed_service):
        raise ValueError('measured kernel or signed service differs from the worker exit proof')
    anon = teardown['conditional_guest_worker_anonymous_pte']
    translations = teardown['conditional_retired_frame_translations']
    if (anon['proof_sha256'] != RECEIPTS[GUEST_WORKER_ANONYMOUS_PTE]
            or anon['previous_page_proof_sha256'] != page['proof_sha256']
            or anon['previous_switch_proof_sha256'] != switch['proof_sha256']
            or anon['translations_proof_sha256'] != translations['proof_sha256']
            or anon['service_sha256'] != signed_service['sha256']
            or anon['kernel_sha256'] != kernel['sha256']):
        raise ValueError('anonymous PTE proof differs from the measured kernel, signed service or translation proof')
    freed = teardown['conditional_guest_worker_page_release']
    if (freed['proof_sha256'] != RECEIPTS[GUEST_WORKER_PAGE_RELEASE]
            or freed['previous_pte_proof_sha256'] != page['proof_sha256']
            or freed['next_fault_proof_sha256'] != anon['proof_sha256']
            or freed['kernel_sha256'] != kernel['sha256'] or freed['service_sha256'] != signed_service['sha256']):
        raise ValueError('page release differs from the measured kernel, service or PTE proof')

    handoff = teardown['conditional_retired_epoch_handoff']
    if (handoff['proof_sha256'] != RECEIPTS[RETIRED_EPOCH_HANDOFF]
            or handoff['allocator_proof_sha256'] != freed['proof_sha256']
            or handoff['alias_proof_sha256'] != translations['proof_sha256']
            or handoff['kernel_sha256'] != kernel['sha256'] or handoff['service_sha256'] != signed_service['sha256']
            or any(handoff[k] != value for k,value in EPOCH_SCOPE.items())):
        raise ValueError('epoch handoff differs from the measured service, kernel or authorization scope')


    custody = teardown['conditional_interleaved_epoch_custody']
    if (custody['proof_sha256'] != RECEIPTS[INTERLEAVED_EPOCH_CUSTODY]
            or custody['single_epoch_proof_sha256'] != handoff['proof_sha256']
            or custody['translation_proof_sha256'] != translations['proof_sha256']
            or custody['kernel_sha256'] != kernel['sha256'] or custody['service_sha256'] != signed_service['sha256']
            or any(custody[k] != value for k,value in CUSTODY_SCOPE.items())):
        raise ValueError('interleaved custody differs from measured worker or stopped handoff')

    cpu = teardown['conditional_completed_cpu_epoch_invalidation']
    if (cpu['proof_sha256'] != RECEIPTS[COMPLETED_CPU_EPOCH_INVALIDATION] or cpu['kernel_sha256'] != kernel['sha256']
            or cpu['service_sha256'] != signed_service['sha256'] or gate.canonical(cpu['scope']) != gate.canonical(CPU_COMPLETION_SCOPE)):
        raise ValueError('completed CPU invalidation differs from the measured kernel or signed worker')
    measured_completion = {k:v for k,v in cpu.items() if k != 'proof_sha256'}
    measured_completion['cpu_completion_proof_sha256'] = cpu['proof_sha256']

    return {'kernel': kernel, 'signed_service': signed_service,
            'conditional_completed_cpu_epoch_invalidation': measured_completion,
            'kernel_exit_proof_sha256': route['proof_sha256'],
            'conditional_interleaved_epoch_custody': {
                'interleaved_custody_proof_sha256': custody['proof_sha256'],
                **{k:v for k,v in custody.items() if k != 'proof_sha256'}},
            'conditional_epoch_handoff': {
                'epoch_handoff_proof_sha256': handoff['proof_sha256'],
                **{k:v for k,v in handoff.items() if k != 'proof_sha256'}},
            'conditional_page_release_and_reallocation': {
                'page_release_proof_sha256': freed['proof_sha256'],
                **{key: value for key, value in freed.items() if key != 'proof_sha256'}},
            'conditional_private_anonymous_fault': {
                'anonymous_pte_proof_sha256': anon['proof_sha256'],
                **{key: anon[key] for key in (
                    'dc_zva_coverage_bytes','direct_guest_user_fault','published_pte_non_global',
                    'published_frame_matches_cleared_frame','dmb_ishst_after_clear_before_publication',
                    'requires_architectural_zva_effect','requires_same_translation_source',
                    'requires_no_intervening_writes','requires_ordinary_private_anonymous_write_fault',
                    'requires_allocator_normal_page_and_memcg_success','requires_stable_kernel_objects_and_abi',
                    'same_frame_reallocated_observed','cow_copy_route_proved','all_aliases_revoked',
                    'remote_tlb_invalidation_proved','dma_exclusion','physical_erasure','safe_reuse_proved')},
                'worker_fault_observed': False},
            'conditional_cpu_switch': {
                'context_switch_proof_sha256': switch['proof_sha256'],
                'requires_completed_serialized_rollover': switch['requires_completed_serialized_rollover'],
                'requires_cpu_in_possible_mask': switch['requires_cpu_in_possible_mask'],
                'pending_cpu_local_vmalle1_before_incoming_ttbr': switch['pending_cpu_local_vmalle1_before_incoming_ttbr'],
                'hardware_tlb_effect_assumed': switch['hardware_tlb_effect_assumed'],
                'safe_reuse_proved': switch['safe_reuse_proved']},
            'conditional_resident_stack_page': {
                'present_pte_proof_sha256': page['proof_sha256'],
                'page_bytes': page['page_bytes'], 'pte_bytes': page['pte_bytes'],
                'requires_reached_present_user_pte': page['requires_reached_present_user_pte'],
                'later_segment_requires_reached_cursor': page['later_segment_requires_reached_cursor'],
                'remote_tlb_invalidation_proved': page['remote_tlb_invalidation_proved'],
                'all_aliases_revoked': page['all_aliases_revoked']},
            'syscall_number': route['syscall_number'],
            'worker_status_argument': route['worker_status_argument'],
            'bytes_in_page_range_request': route['bytes_in_page_range_request'],
            'requires_reached_ordinary_mm_cut': route['requires_reached_ordinary_mm_cut'],
            'last_mm_user_required_for_unmap': route['last_mm_user_required_for_unmap'],
            'requires_stack_vma_in_same_mm': route['requires_stack_vma_in_same_mm'],
            'worker_exit_observed': False, 'physical_disposal': None}


def check_release_signer_pin(actual, expected):
    if actual != expected:
        raise ValueError('release signer differs from the independently selected SPKI SHA-256')


def pinned_release(directory, verification_key, trusted_client, expected):
    # OpenSSL reads the caller's file once. The same parsed public key supplies
    # the SPKI identity and the private snapshot used for receipt verification.
    with tempfile.TemporaryDirectory(prefix='zdr-release-signer-') as tmp:
        snapshot = Path(tmp) / 'verification.pem'
        export = subprocess.run(['openssl', 'pkey', '-pubin', '-in', str(verification_key),
                                 '-pubout', '-out', str(snapshot)], stdin=subprocess.DEVNULL, capture_output=True)
        if export.returncode:
            raise ValueError('cannot read the selected release public key')
        der = subprocess.check_output(['openssl', 'pkey', '-pubin', '-in', str(snapshot),
                                       '-pubout', '-outform', 'DER'], stdin=subprocess.DEVNULL)
        actual = hashlib.sha256(der).hexdigest()
        check_release_signer_pin(actual, expected)
        return gate.validate_release(directory, snapshot, trusted_client), actual


def validate(directory, verification_key, trusted_client, profile, live_relay=None, *,
             verify_eif_bytes=False, verify_eif_payloads=False, verify_eif_bootstrap=False,
             expected_release_signer_spki_sha256=None):
    if trusted_client is None:
        raise ValueError('a paired trusted client executable is required')
    if expected_release_signer_spki_sha256 is None:
        release = gate.validate_release(directory, verification_key, trusted_client)
    else:
        release, signer = pinned_release(directory, verification_key, trusted_client,
                                        expected_release_signer_spki_sha256)
    selected = selected_profile(profile)
    artifacts, inputs = release['artifacts'], release['build']['inputs']
    if inputs['target'] != 'aarch64-unknown-linux-musl':
        raise ValueError('the selected application requires the ARM64 Linux musl target')
    if artifacts['image/service']['sha256'] != selected['service_sha256']:
        raise ValueError(f'packaged executable differs from the full {profile} service ELF')
    if release['trusted_client']['sha256'] != selected['client_sha256']:
        raise ValueError('signed trusted client differs from the selected client ELF')
    if (artifacts['image/model.bf16'] != selected['model']
            or inputs['tokenizer_sha256'] != selected['tokenizer_sha256']):
        raise ValueError('signed Qwen weights or tokenizer differ from the selected application')
    for path, sha in selected['tokenizer_files'].items():
        if inputs['source']['files'].get(path, {}).get('sha256') != sha:
            raise ValueError(f'signed build contains a different tokenizer table: {path}')

    # Both Rust config structs use deny_unknown_fields. Compare typed JSON so
    # booleans or floating-point values cannot compare equal to Rust integers.
    manifest = dict(version=1, executable_sha256=selected['service_sha256'],
                    model_sha256=selected['model']['sha256'], model_bytes=selected['model']['bytes'],
                    tokenizer_sha256=selected['tokenizer_sha256'])
    inspection = release['eif_inspection']
    pcrs = gate.checked_eif_description(inspection['description'])
    measurements = signed_json(directory, artifacts, 'measurements.json')
    if (inspection['eif'] != artifacts['service.eif']
            or gate.checked_measurements(measurements['Measurements']) != pcrs):
        raise ValueError('signed EIF inspection and measured artifacts differ')
    policy = {'manifest': manifest, **{k.lower(): v for k, v in pcrs.items()}}
    if gate.canonical(signed_json(directory, artifacts, 'image/deployment.json')) != gate.canonical(manifest):
        raise ValueError('signed image/deployment.json differs from the selected native configuration')
    parsed_policy, raw_policy = signed_json_snapshot(directory, artifacts, 'client-policy.json')
    if gate.canonical(parsed_policy) != gate.canonical(policy):
        raise ValueError('signed client-policy.json differs from the selected native configuration')

    teardown = selected['ordinary_worker_teardown']
    if teardown['service_sha256'] != artifacts['image/service']['sha256']:
        raise ValueError('worker teardown proof selects a different signed service')
    session = selected['same_client_session']
    if session['service_elf_sha256'] != artifacts['image/service']['sha256'] or session['client_elf_sha256'] != release['trusted_client']['sha256']:
        raise ValueError('observed client session proof selects a different signed service or client')
    if selected['client_signature_verification']['client_elf_sha256'] != release['trusted_client']['sha256']:
        raise ValueError('signature proof selects a different signed trusted client')
    standard_policy = packaged_policy.matches(raw_policy, manifest, pcrs)
    conditional = selected['conditional_application_evidence']
    if (conditional['service_profile'] != profile
            or conditional['service_elf_sha256'] != artifacts['image/service']['sha256']
            or conditional['client_elf_sha256'] != release['trusted_client']['sha256']
            or conditional['checkpoint_sha256'] != artifacts['image/model.bf16']['sha256']):
        raise ValueError('conditional references differ from the signed service, client or checkpoint')
    source_comparison = signed_source_comparison(conditional['enrolled_callback']['ordinary_source_sha256'],
                                                inputs['source']['files'])
    result = {'signed_release_sha256': hashlib.sha256(gate.canonical(release)).hexdigest(),
            'service_profile': profile, 'service': artifacts['image/service'],
            'manifest_sha256': artifacts['image/deployment.json']['sha256'],
            'client_policy_sha256': artifacts['client-policy.json']['sha256'],
            'packaged_policy_bytes_match': standard_policy,
            'trusted_client': release['trusted_client'], 'model': selected['model'],
            'public_reference_case': selected['public_case'],
            'model_loader_sha256': selected['model_loader_sha256'],
            'service_transport_open': selected['service_transport_open'],
            'client_second_flight': selected['client_second_flight'],
            'first_flight_stream': selected['first_flight_stream'],
            'application_receipt_verdict': selected['application_receipt_verdict'],
            'native_transport_handoff': selected['native_transport_handoff'],
            'paired_native_sessions': selected['paired_native_sessions'],
            'conditional_application_evidence': conditional | {'signed_callback_source_inventory': source_comparison},
            'service_first_request_key_origin': selected['service_first_request_key_origin'],
            'service_nsm_request': selected['service_nsm_request'],
            'attestation_document_to_client': selected['attestation_document_to_client'],
            'client_signature_verification': selected['client_signature_verification'],
            'same_client_session': session | {'packaged_policy_bytes_match': standard_policy,
                'signed_release_build_source_inventory': signed_source_comparison(session['ordinary_source_sha256'], inputs['source']['files'])},
            'client_second_flight_tag': selected['client_second_flight_tag'],
            'service_accepted_socket': selected['service_accepted_socket'],
            'eif_measurement_stream': selected['eif_measurement_stream'],
            'eif_bootstrap_profile': selected['eif_bootstrap_profile'],
            'ordinary_worker_teardown': teardown,
            'tokenizer_sha256': selected['tokenizer_sha256'], 'eif': artifacts['service.eif'],
            'pcrs': pcrs, 'evidence_sha256': selected['evidence_sha256'],
            'service_constructor_and_agreement_sha256': selected['service_constructor_and_agreement_sha256'],
            'service_constructor_return': selected['service_constructor_return'],
            'scope': 'Signed artifact selection for the qualified ordinary-return application and its conditional channel and client contracts.',
            'live_attestation_checked': False, 'whole_application_proved': False}
    if verify_eif_bytes or verify_eif_payloads or verify_eif_bootstrap:
        result['eif_byte_measurements'] = eif_measurements.verify(
            directory / 'service.eif', result['eif'], pcrs, inspection['description']['IsSigned'],
            payload_artifacts=artifacts if verify_eif_payloads or verify_eif_bootstrap else None,
            bootstrap_profile=selected['eif_bootstrap_profile']['components'] if verify_eif_bootstrap else None)
    if verify_eif_bootstrap:
        result['measured_bootstrap_supervision'] = matched_bootstrap_supervision(
            teardown, result['eif_byte_measurements'], result['service'])
        result['measured_worker_exit'] = matched_worker_exit(
            teardown, result['eif_byte_measurements'], result['service'])
    if expected_release_signer_spki_sha256 is not None:
        # Preserve the offline report digest used in v2 witness endorsements.
        result['offline_qualification_sha256'] = gate.fingerprint(result)
        result['release_signer_spki_der_sha256'] = signer
    if live_relay is not None:
        result['live_session'] = observe_session(directory, trusted_client, result, selected['public_case'], live_relay)
        result['live_attestation_checked'] = True
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, required=True)
    parser.add_argument('--verification-key', type=Path, required=True)
    parser.add_argument('--expected-release-signer-spki-sha256',
                        help='independently authorized SHA-256 of the release public key in DER SPKI form')
    parser.add_argument('--trusted-client', type=Path, required=True)
    parser.add_argument('--service-profile', choices=('original', 'framed'), required=True)
    parser.add_argument('--verify-eif-bytes', action='store_true',
                        help='independently recompute the approved PCR0, PCR1 and PCR2 from the ARM64 EIF v4 file')
    parser.add_argument('--verify-eif-payloads', action='store_true',
                        help='also verify the packaged files and command inside the measured customer ramdisk')
    parser.add_argument('--verify-eif-bootstrap', action='store_true',
                        help='also check the selected reference kernel, command line, init and NSM module')
    parser.add_argument('--live-relay', metavar='HOST:PORT',
                        help='run the qualified ARM64 client on the public reference question against this relay')
    args = parser.parse_args()
    try:
        result = validate(args.directory, args.verification_key, args.trusted_client, args.service_profile,
                          args.live_relay, verify_eif_bytes=args.verify_eif_bytes,
                          verify_eif_payloads=args.verify_eif_payloads, verify_eif_bootstrap=args.verify_eif_bootstrap,
                          expected_release_signer_spki_sha256=args.expected_release_signer_spki_sha256)
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.exit(1, str(error) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
