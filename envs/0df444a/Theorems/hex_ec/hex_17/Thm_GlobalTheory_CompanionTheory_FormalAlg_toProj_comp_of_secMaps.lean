-- Prove2me | Theorems.hex_ec.hex_17.Thm_GlobalTheory_CompanionTheory_FormalAlg_toProj_comp_of_secMaps
-- name    : GlobalTheory.CompanionTheory.FormalAlg.toProj_comp_of_secMaps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:10:10.312297+00:00
-- url     : https://prove2.me/theorems/ec17e735-aa88-5d99-bbf3-7137ee0f859e
-- title:
--   Formal Alg: to Proj comp of sec Maps
-- statement:
--   The Formal Alg construction uses the to Proj comp of sec Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L145-L152

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.toProj_comp_of_secMaps {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L : LB Y} {B : LB Z}
    (g : Z ⟶ Y) (f : Y ⟶ Spec (CommRingCat.of R)) (f' : Z ⟶ Spec (CommRingCat.of R)) (hf : g ≫ f = f')
    (s : Fin (M + 1) → L.Sec) (t : Fin (M + 1) → B.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
    (ht : ⨆ i, nonzeroLocus (t i) = ⊤) (w : LB.Iso B (L.pull g))
    (h : ∀ l, SecMaps w (t l) (Cartier.secPull (s l) g)) : g ≫ toProj f s hs = toProj f' t ht := by sorry
