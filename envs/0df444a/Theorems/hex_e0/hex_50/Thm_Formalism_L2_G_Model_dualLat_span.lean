-- Prove2me | Theorems.hex_e0.hex_50.Thm_Formalism_L2_G_Model_dualLat_span
-- name    : Formalism.L2.G.Model.dualLat_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:36:54.717856+00:00
-- url     : https://prove2.me/theorems/e050b824-816a-4e71-aa18-2aaf09976e15
-- title:
--   Model: dual Lat span
-- statement:
--   The Model construction uses the dual Lat span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/ElementaryDivisorBasis.lean#L112-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/ElementaryDivisorBasis.lean#L112-L160

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.dualLat_span {O Kf V : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V]
    [Module O V] [IsScalarTower O Kf V] {I : Type} [Finite I] (x : Module.Basis I Kf V) (a : I → Kf)
    (ha : ∀ i, a i ≠ 0) :
    dualLat O Kf (Submodule.span O (Set.range fun i => a i • x i)) =
      Submodule.span O (Set.range fun i => (a i)⁻¹ • x.coord i) := by sorry
