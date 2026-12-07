let CANDIDATE_CHACHA20_STREAM_RESUME_STATE =
  let bound=rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL)))) in
  let short=chacha20_stream_dispatch_short_return bound CANDIDATE_CHACHA20_STREAM_FINAL_BLOCK_CACHE
  and mixed=chacha20_stream_mixed_from CANDIDATE_CHACHA20_STREAM_DISPATCH_PREFIX bound CANDIDATE_CHACHA20_STREAM_FINAL_BLOCK_CACHE in
  chacha20_stream_fixed_return (chacha20_stream_length_return
   (chacha20_stream_cases ~keep_cache:true bound true CANDIDATE_CHACHA20_STREAM_DISPATCH_ZERO_COUNTER
      CANDIDATE_CHACHA20_STREAM_DISPATCH_ALIGNED short mixed));;
