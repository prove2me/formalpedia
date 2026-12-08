-- Prove2me | Theorems.hex_de.hex_34.Thm_Formalism_L2_Col_vdil_isTr
-- name    : Formalism.L2.Col.vdil_isTr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:44:09.147307+00:00
-- url     : https://prove2.me/theorems/de348f4d-eafc-5080-a5ec-fe414e97cb3d
-- title:
--   Col: vdil is Tr
-- statement:
--   The Col construction uses the vdil is Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L310-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L310-L315

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)

theorem Formalism.L2.Col.vdil_isTr {X : Fields} {n : ℕ} (σ₀ : X.K →+* ℂ) (γ : GL (Fin n) X.E) (z : FrS X σ₀ n) :
    IsTr (atInf (embAt σ₀ X.emb) γ.1) (frMul σ₀ γ⁻¹ z) z := by sorry
