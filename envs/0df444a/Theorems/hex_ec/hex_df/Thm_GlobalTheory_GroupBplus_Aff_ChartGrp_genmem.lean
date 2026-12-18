-- Prove2me | Theorems.hex_ec.hex_df.Thm_GlobalTheory_GroupBplus_Aff_ChartGrp_genmem
-- name    : GlobalTheory.GroupBplus.Aff.ChartGrp.genmem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:55:18.313484+00:00
-- url     : https://prove2.me/theorems/ecdf35f0-f9ea-567e-8d48-cf99e13291b2
-- title:
--   Chart Grp: genmem
-- statement:
--   The Chart Grp construction uses the genmem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPrechartGroup.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPrechartGroup.lean#L33-L47

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMapComp
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_6b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartRangeInjectiveEmbeddingStatement
import Definitions.hex_75.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveEmbeddingMinimalPrimeStatement
import Definitions.hex_17.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAlgebraicTensorChartRingStatement
import Definitions.hex_b5.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroup
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.ChartGrp

theorem GlobalTheory.GroupBplus.Aff.ChartGrp.genmem : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) (W : G.left.Opens) (B L : Type) [CommRing B] [IsDomain B] [Field L] [Algebra R B] [Algebra R L] (em : B →ₐ[R] L), Function.Injective em → ∀ z : SpAlg R B ⟶ G, (Set.range z.left ∩ (W : Set G.left)).Nonempty → Set.range (spOver em ≫ z).left ⊆ W := by sorry
