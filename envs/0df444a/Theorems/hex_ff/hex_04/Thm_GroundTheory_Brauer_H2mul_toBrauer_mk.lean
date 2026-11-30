-- Prove2me | Theorems.hex_ff.hex_04.Thm_GroundTheory_Brauer_H2mul_toBrauer_mk
-- name    : GroundTheory.Brauer.H2mul.toBrauer_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T06:11:50.659051+00:00
-- url     : https://prove2.me/theorems/ff04fd58-5151-585c-a458-9e15c7b66029
-- title:
--   H2mul: to Brauer mk
-- statement:
--   The H2mul construction uses the to Brauer mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/CrossedProductInj.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/CrossedProductInj.lean#L169-L170

import Mathlib
import Definitions.hex_e2.hex_ee.Def_GroundTheory_Brauer_CrossedProduct
import Definitions.hex_cb.hex_d7.Def_GroundTheory_Brauer_CrossedProductSimple
import Definitions.hex_af.hex_65.Def_GroundTheory_Brauer_CrossedProductMaps
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_cd.hex_32.Def_GroundTheory_Brauer_MulDistribMulActionQuotientFixedPoints
import Definitions.hex_06.hex_6c.Def_GroundTheory_Brauer_CrossedProductInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open groupCohomology
universe u v
open GroundTheory.Brauer.H2mul
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
variable {K L}

theorem GroundTheory.Brauer.H2mul.toBrauer_mk (c : mulCocycles₂ (L ≃ₐ[K] L) Lˣ) :
    toBrauer K L (mk _ _ c) = ⟦csaOf K (CrossedProduct (isMulCocycle₂_of_mem c))⟧ := by sorry

attribute [defeq] GroundTheory.Brauer.H2mul.toBrauer_mk
