-- Prove2me | Theorems.hex_f8.hex_5c.Thm_GlobalTheory_TrueGeo_HtEvalUp_le_mul_finsum_cond
-- name    : GlobalTheory.TrueGeo.HtEvalUp.le_mul_finsum_cond
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:50:52.656809+00:00
-- url     : https://prove2.me/theorems/f85c5199-75f1-5288-b6d3-bdb0364b3f06
-- title:
--   Ht Eval Up: le mul finsum cond
-- statement:
--   The Ht Eval Up construction uses the le mul finsum cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMetricGeneratedSectionsBound.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMetricGeneratedSectionsBound.lean#L18-L27

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_dc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtEqOfResidueFieldHom
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_1f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtEvalUp

theorem GlobalTheory.TrueGeo.HtEvalUp.le_mul_finsum_cond {α : Type} {p : α → Prop} {d : ℕ} (hd : Nat.card {y // p y} = d) (hd0 : d ≠ 0)
    (r c : ℝ) (f g : α → ℝ) (h : ∀ y, p y → c + g y ≤ r * f y) :
    (d : ℝ) * c + ∑ᶠ (y) (_ : p y), g y ≤ r * ∑ᶠ (y) (_ : p y), f y := by sorry
