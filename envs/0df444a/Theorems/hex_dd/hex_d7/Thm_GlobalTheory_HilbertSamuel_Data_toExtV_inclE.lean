-- Prove2me | Theorems.hex_dd.hex_d7.Thm_GlobalTheory_HilbertSamuel_Data_toExtV_inclE
-- name    : GlobalTheory.HilbertSamuel.Data.toExtV_inclE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:23:29.900714+00:00
-- url     : https://prove2.me/theorems/ddd73bfa-a7a5-5982-8be7-c87e81bb659b
-- title:
--   Data: to Ext V incl E
-- statement:
--   The Data construction uses the to Ext V incl E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L128-L130

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Data
variable {X : Data F} (E : Type) [Field E] [NumberField E] [Algebra F E]
variable (X)

theorem GlobalTheory.HilbertSamuel.Data.toExtV_inclE {j : ℕ} (hj : j ≤ X.T) (f : H0 X.str (X.adj₂ j) ⊤) :
    X.toExtV E j (X.inclE hj f) = (X.baseChange E).inclE hj (X.toExt₂ E j f) := by sorry
