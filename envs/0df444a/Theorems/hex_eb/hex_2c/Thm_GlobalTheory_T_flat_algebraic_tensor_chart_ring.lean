-- Prove2me | Theorems.hex_eb.hex_2c.Thm_GlobalTheory_T_flat_algebraic_tensor_chart_ring
-- name    : GlobalTheory.T.flat_algebraic_tensor_chart_ring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:45:10.227656+00:00
-- url     : https://prove2.me/theorems/eb2c1c56-ae46-5a1a-a0fc-d48492b5ff4a
-- title:
--   T: flat algebraic tensor chart ring
-- statement:
--   The T construction uses the flat algebraic tensor chart ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAlgebraicTensorChartRingStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAlgebraicTensorChartRingStatement.lean#L18-L19

import Mathlib
import Definitions.hex_31.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAlgebraicTensorChartRing
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMapComp
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_17.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAlgebraicTensorChartRingStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_algebraic_tensor_chart_ring : ∀ (R : Type) [CommRing R] [IsDomain R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (q : PrimeSpectrum R) (c : PreChart G N q), Module.Flat R (c.C ⊗[R] c.C) ∧ Algebra.IsAlgebraic R (c.C ⊗[R] c.C) := by sorry
