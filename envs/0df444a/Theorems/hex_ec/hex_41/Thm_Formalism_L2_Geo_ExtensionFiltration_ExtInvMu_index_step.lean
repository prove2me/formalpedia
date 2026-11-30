-- Prove2me | Theorems.hex_ec.hex_41.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_index_step
-- name    : Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.index_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:18:54.55055+00:00
-- url     : https://prove2.me/theorems/ec410c24-8fcf-5840-8a14-eb192b36e727
-- title:
--   Ext Inv Mu: index step
-- statement:
--   The Ext Inv Mu construction uses the index step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L87-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L87-L114

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']

theorem Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.index_step (A : HLat K) (P : Submodule (𝓞 K) A.V) (x : A.V)
    (h : P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 K) {x}).toAddSubgroup ≠ 0) :
    (ext K' A P).toAddSubgroup.relIndex (ext K' A (P ⊔ Submodule.span (𝓞 K) {x})).toAddSubgroup ≠ 0 ∧
    (ext K' A P).toAddSubgroup.relIndex (ext K' A (P ⊔ Submodule.span (𝓞 K) {x})).toAddSubgroup ≤
      P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 K) {x}).toAddSubgroup ^ finrank K K' := by sorry
