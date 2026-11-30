-- Prove2me | Theorems.hex_fe.hex_e7.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_base_change_emb_smul
-- name    : Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.base_change_emb_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:10.849128+00:00
-- url     : https://prove2.me/theorems/fee7c945-a8b0-5bc0-979b-cf42e4a3d483
-- title:
--   Ext Inv Mu: base change emb smul
-- statement:
--   The Ext Inv Mu construction uses the base change emb smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L48-L54

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.base_change_emb_smul (A : HLat K) (r : 𝓞 K) (x : A.V) :
    e1 K' A (r • x) = algebraMap (𝓞 K) (𝓞 K') r • e1 K' A x := by sorry
