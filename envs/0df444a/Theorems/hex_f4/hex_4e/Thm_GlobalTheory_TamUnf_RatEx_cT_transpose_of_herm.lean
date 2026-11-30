-- Prove2me | Theorems.hex_f4.hex_4e.Thm_GlobalTheory_TamUnf_RatEx_cT_transpose_of_herm
-- name    : GlobalTheory.TamUnf.RatEx.cT_transpose_of_herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:40.520433+00:00
-- url     : https://prove2.me/theorems/f44ede36-4393-509a-944b-e0ba4f4d1965
-- title:
--   Rat Ex: c T transpose of herm
-- statement:
--   The Rat Ex construction uses the c T transpose of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSpecialUnitary.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSpecialUnitary.lean#L14-L29

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
open GlobalTheory GlobalTheory.TamUnf GlobalTheory.TamUnf.RatEx
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.TamUnf.RatEx.cT_transpose_of_herm {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {G δ : Matrix (Fin r) (Fin r) E} (h : ∀ x y, herm G (δ *ᵥ x) (δ *ᵥ y) = herm G x y) :
    Formalism.UG.cT ((IsCMField.complexConj E).toAlgHom : E →+* E) δ * Gᵀ * δ = Gᵀ := by sorry
