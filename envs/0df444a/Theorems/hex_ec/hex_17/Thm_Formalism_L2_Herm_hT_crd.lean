-- Prove2me | Theorems.hex_ec.hex_17.Thm_Formalism_L2_Herm_hT_crd
-- name    : Formalism.L2.Herm.hT_crd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:36:12.707612+00:00
-- url     : https://prove2.me/theorems/ec1758e6-e2e4-4707-b74d-2067f546c2ea
-- title:
--   Herm: h T crd
-- statement:
--   The Herm construction uses the h T crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/InLocalDiscriminantKernel.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/InLocalDiscriminantKernel.lean#L21-L31

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Herm
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Herm.hT_crd (hc : CMData F E) (S : HSpace E) (x y : S.V) :
    S.hT x y = hform (hc.sig : E →+* E) S.gram (crd S x) (crd S y) := by sorry
