-- Prove2me | Theorems.hex_dd.hex_8c.Thm_P2M_GlobalTheory_VertOrd_abv_prod__f77f3703e1e5
-- name    : P2M_GlobalTheory_VertOrd_abv_prod__f77f3703e1e5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:42:27.249644+00:00
-- url     : https://prove2.me/theorems/dd8c13e2-1307-5793-8cf0-a1f66e769dfd
-- title:
--   P2 M Global Theory Vert Ord abv prod  f77f3703e1e5: P2 M Global Theory Vert Ord abv prod  f77f3703e1e5
-- statement:
--   The P2 M Global Theory Vert Ord abv prod  f77f3703e1e5 construction uses the P2 M Global Theory Vert Ord abv prod  f77f3703e1e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightBoundedByPrimeWeights.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightBoundedByPrimeWeights.lean#L67-L71

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfIntegralValuationBound
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertOrd

theorem P2M_GlobalTheory_VertOrd_abv_prod__f77f3703e1e5 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (s : Finset ℕ) (f : ℕ → K) :
    w (∏ i ∈ s, f i) = ∏ i ∈ s, w (f i) := by sorry

alias «GlobalTheory».«VertOrd».«abv_prod'» := P2M_GlobalTheory_VertOrd_abv_prod__f77f3703e1e5
