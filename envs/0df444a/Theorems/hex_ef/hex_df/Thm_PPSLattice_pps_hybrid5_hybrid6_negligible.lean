-- Prove2me | Theorems.hex_ef.hex_df.Thm_PPSLattice_pps_hybrid5_hybrid6_negligible
-- name    : PPSLattice.pps_hybrid5_hybrid6_negligible
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:15:11.651223+00:00
-- url     : https://prove2.me/theorems/efdf6038-1482-53a2-9bfc-459b563618e7
-- title:
--   Adaptive Hybrid 5 to Hybrid 6 from decisional LWE
-- statement:
--   Under the lattice parameter bounds and decisional LWE, Hybrid 5 and Hybrid 6 have negligibly different acceptance probabilities for both the mode and payload experiments. All challenge generation and adaptive replay use the uniform finite-coin machine model.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26, Hybrid 5 to Hybrid 6.

import Definitions.hex_75.hex_0b.Def_PPSLattice_Hybrid56PPTAdapter
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.pps_hybrid5_hybrid6_negligible (P : Params) (c : ℕ) (hP : P.Valid c) (hLWE : LWEHardFor P)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hC : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb)
    (hf : F.Efficient) (hg : G.Efficient) (hB : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsHybrid56LWE P K sC H F G payload A lam true) true).toReal -
        ((ppsHybrid56LWE P K sC H F G payload A lam false) true).toReal|) := by sorry
