-- Prove2me | Theorems.hex_e5.hex_bb.Thm_PvsNP_NativeSelfFeed_feed_computable_tidily_in_polytime
-- name    : PvsNP.NativeSelfFeed.feed_computable_tidily_in_polytime
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T08:15:45.662117+00:00
-- url     : https://prove2.me/theorems/e5bb1302-423b-5d99-a635-59ce63882885
-- title:
--   Uniform polynomial-time construction of a native fixed-prefix specialization
-- statement:
--   The input consists of a native multitape machine descriptor and a finite Boolean prefix, encoded as a pair. Prove that one tidy polynomial-time multitape machine computes the canonical encoding of the specialized descriptor `feed`. The bound is polynomial in the combined encoded length, uniformly over the descriptor and prefix. The construction tests whether the original machine advances and stays live once per prefix bit from blank work tapes. On success it installs a fresh prelude that performs the collected work actions and emits their outputs while holding the physical input head fixed. On failure it returns the original descriptor. The complexity claim covers both branches and arbitrary descriptors.
-- source:
--   Computational counterpart of the native prefix specialization theorem, https://prove2.me/theorems/5067701f-c469-59d6-b390-9ddae6916383 .

import Definitions.hex_e4.hex_4f.Def_PvsNP_NativeSelfFeed
import Definitions.hex_b2.hex_1d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_PolyTime

set_option autoImplicit false

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal PvsNP.NativeSelfFeed

theorem PvsNP.NativeSelfFeed.feed_computable_tidily_in_polytime :
    ComputableTidilyInPolyTime
      (fun x : Desc × List Bool => feed x.1 x.2)
      (encPair eDesc encBits) eDesc := by sorry
