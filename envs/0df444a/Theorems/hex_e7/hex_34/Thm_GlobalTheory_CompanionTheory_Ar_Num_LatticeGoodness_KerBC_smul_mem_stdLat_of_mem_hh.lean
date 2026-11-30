-- Prove2me | Theorems.hex_e7.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_smul_mem_stdLat_of_mem_hh
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.smul_mem_stdLat_of_mem_hh
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:06:16.082865+00:00
-- url     : https://prove2.me/theorems/e734d22e-5bfc-5b21-ab14-a7ccce899085
-- title:
--   Ker BC: smul mem std Lat of mem hh
-- statement:
--   The Ker BC construction uses the smul mem std Lat of mem hh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L206-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L206-L227

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
open GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.smul_mem_stdLat_of_mem_hh {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type}
    [Zero F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s)
    (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : F → Ω)
    (hw : mulLat w (stdLat R _) ≤ D.af R p χ) {v : Fin n → Ω} (hv : v ∈ D.hh R p χ) :
    w • v ∈ stdLat R _ := by sorry
