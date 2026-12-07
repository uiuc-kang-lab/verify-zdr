(* Exact function images for the Rust provider caller and OpenSSL EVP entries. *)
needs "arm/proofs/base.ml";;

let client_nitro_mc = define_assert_word_list "client_nitro_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_NITRO")))
  [0xd10303ff;0xa9097bfd;0xf90053f5;0xa90b4ff4;0x910243fd;0xaa0203f4;
   0xaa0103f5;0xaa0803f3;0x940000d0;0x910003e8;0xaa1503e1;0xaa1403e2;
   0x910003f4;0x9400017e;0xb94003e8;0x36000088;0x91002280;0x97fffe58;
   0x14000018;0x3cc08280;0x3cc18281;0xf94027e1;0x3cc28282;0xad3e07a0;
   0x3cc38280;0xf101043f;0xad3f03a2;0x540002a2;0xf100c03f;0x540001a1;
   0xad7e07a0;0x52800028;0x3cde03a2;0x3c801260;0x3c811261;0x3c821262;
   0x39000268;0xa94b4ff4;0xf94053f5;0xa9497bfd;0x910303ff;0xd65f03c0;
   0x3900027f;0xa94b4ff4;0xf94053f5;0xa9497bfd;0x910303ff;0xd65f03c0;
   0xd0000fe3;0x9111c063;0xaa1f03e0;0x52800802;0x9407991e];;

let client_rust_md_mc = define_assert_word_list "client_rust_md_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_RUST_MD")))
  [0x1401f283];;
let CLIENT_RUST_MD_EXEC=ARM_MK_EXEC_RULE client_rust_md_mc;;

let client_md_mc = define_assert_word_list "client_md_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_MD")))
  [0x90000c60;0x9115c000;0xd65f03c0];;
let CLIENT_MD_EXEC=ARM_MK_EXEC_RULE client_md_mc;;

let client_evp_update_mc = define_assert_word_list "client_evp_update_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_EVP_UPDATE")))
  [0xa9bf7bfd;0x910003fd;0xb4000262;0xf9400c08;0x37580288;0xf940140a;
   0xb500032a;0xf9400409;0xb4000129;0x37400108;0xf9403928;0xb40000c8;
   0xf9404923;0xb40003c3;0xf9401c00;0xa8c17bfd;0xd61f0060;0xf9401803;
   0xb40005a3;0xa8c17bfd;0xd61f0060;0x52800020;0xa8c17bfd;0xd65f03c0;
   0x97fffb11;0x90fff140;0x912a3000;0xb0fff0c2;0x91282042;0x528030e1;
   0x1400001c;0xb9400149;0x52983e0b;0x6a0b013f;0x54fffca0;0xf940194a;
   0xb4fffc6a;0x7104013f;0x54000180;0x7102013f;0x54000181;0xa8c17bfd;
   0x14008877;0x97fffafe;0x90fff140;0x912a3000;0xb0fff0c2;0x91282042;
   0x528034c1;0x14000009;0xa8c17bfd;0x140088e4;0x97fffaf5;0x90fff140;
   0x912a3000;0xb0fff0c2;0x91282042;0x52803381;0x97fffb2c;0x528000c0;
   0x528017a1;0xaa1f03e2;0x97fffb68;0x2a1f03e0;0xa8c17bfd;0xd65f03c0];;

let client_evp_init_mc = define_assert_word_list "client_evp_init_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_EVP_INIT")))
  [0xaa0203e3;0xaa1f03e2;0x17fffeb5];;
let CLIENT_EVP_INIT_EXEC=ARM_MK_EXEC_RULE client_evp_init_mc;;
let client_evp_update_size=CONV_RULE (RAND_CONV LENGTH_CONV)
 (AP_TERM `LENGTH:(byte list)->num` client_evp_update_mc);;
let _,client_evp_update_prefix,CLIENT_EVP_UPDATE_PREFIX_EXEC=mk_sublist_of_mc
 "client_evp_update_prefix" client_evp_update_mc (`0`,`64`) client_evp_update_size;;
let _,client_evp_update_empty_ret,CLIENT_EVP_UPDATE_EMPTY_RET_EXEC=mk_sublist_of_mc
 "client_evp_update_empty_ret" client_evp_update_mc (`84`,`12`) client_evp_update_size;;
let SHA384_EVP_CODE_IMAGE = prove
   (`!s pc code. aligned_bytes_loaded s pc code <=>
      4 divides val pc /\ read (memory :> bytes(pc,LENGTH code)) s = num_of_bytelist code`,
    REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
      SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;


let sha384_evp_epilogue_image=GENL [`s:armstate`;`a:int64`]
  (REWRITE_RULE[fst CLIENT_EVP_UPDATE_EMPTY_RET_EXEC] (SPECL[`s:armstate`;`a:int64`;`client_evp_update_empty_ret:byte list`] SHA384_EVP_CODE_IMAGE));;
