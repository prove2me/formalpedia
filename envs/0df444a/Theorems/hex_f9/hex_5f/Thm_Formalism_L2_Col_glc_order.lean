-- Prove2me | Theorems.hex_f9.hex_5f.Thm_Formalism_L2_Col_glc_order
-- name    : Formalism.L2.Col.glc_order
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:38:17.930492+00:00
-- url     : https://prove2.me/theorems/f95f9104-c081-56dd-bf7e-1907844a352f
-- title:
--   Col: glc order
-- statement:
--   The Col construction uses the glc order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L31-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L31-L59

import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (kv)
variable {X : Fields} {Pr : Primes X} {hc : Formalism.BasicNotions.CMData X.F X.E} (hPr : Pr.Ok) (S : GSplit (Pr := Pr) hc) {m : ℕ}
  (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (hCh : Ch.Ok)

theorem Formalism.L2.Col.glc_order {g : ℕ} [Fact g.Prime] {K : Type} [Field K] (σ₀ : K →+* ℂ) (om₀ : (ZMod g)ˣ →* Kˣ) (hinj : Function.Injective om₀) :
    orderOf (MulChar.ofUnitHom ((Units.map σ₀.toMonoidHom).comp om₀) : MulChar (ZMod g) ℂ) = g - 1 := by sorry
