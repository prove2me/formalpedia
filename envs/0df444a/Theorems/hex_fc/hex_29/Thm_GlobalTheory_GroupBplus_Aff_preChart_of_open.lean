-- Prove2me | Theorems.hex_fc.hex_29.Thm_GlobalTheory_GroupBplus_Aff_preChart_of_open
-- name    : GlobalTheory.GroupBplus.Aff.preChart_of_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:21.697814+00:00
-- url     : https://prove2.me/theorems/fc291f5e-4f1d-5548-93ba-39d39beaeb35
-- title:
--   Aff: pre Chart of open
-- statement:
--   The Aff construction uses the pre Chart of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDenseOpenAnalytic.lean#L42-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDenseOpenAnalytic.lean#L42-L127

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDenseOpenAnalytic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff

theorem GlobalTheory.GroupBplus.Aff.preChart_of_open : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [IsSeparated G.hom]
    (N : ℕ) (q : PrimeSpectrum R) (r : R), r ∉ q.asIdeal → ∀ (C : Type) [CommRing C] [Algebra R C]
    [Algebra (Localization.Away r) C] [IsScalarTower R (Localization.Away r) C] [Module.Finite (Localization.Away r) C]
    [Module.Free (Localization.Away r) C] (U : (pullback ((𝟙 G) ^ N : G ⟶ G).left η[G].left).Opens)
    (e : Sp C ≅ U.toScheme),
    e.hom ≫ U.ι ≫ pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom = spMap (algebraMap R C) →
    (∀ t, (pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom) t = q → t ∈ U) →
    Nonempty (PreChart G N q) := by sorry
