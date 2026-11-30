-- Prove2me | Theorems.hex_f2.hex_98.Thm_P2M_GlobalTheory_EtC_CupSpec_pv___left_df65c3a70c19
-- name    : P2M_GlobalTheory_EtC_CupSpec_pv___left_df65c3a70c19
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:12.168919+00:00
-- url     : https://prove2.me/theorems/f2986e6a-af90-5995-a035-fbb2e3c69399
-- title:
--   P2 M Global Theory Et C Cup Spec pv   left df65c3a70c19: P2 M Global Theory Et C Cup Spec pv   left df65c3a70c19
-- statement:
--   The P2 M Global Theory Et C Cup Spec pv   left df65c3a70c19 construction uses the P2 M Global Theory Et C Cup Spec pv   left df65c3a70c19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L141-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L141-L153

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}

theorem P2M_GlobalTheory_EtC_CupSpec_pv___left_df65c3a70c19 {n₁ : ℤ} (hn : n + 1 = n₁) (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m)
    (w : ℤ) (p r : ℕ) (y : Sx E p U) (z : Sx E r U) (s s' t : ℤ) (hs : -(p : ℤ) + n = s) (hs' : s + 1 = s')
    (ht : -(r : ℤ) + m = t) (h : s' + t = w) :
    μ.mul U s' t w h (Sec.map (I.d s s') (ev a p s hs U y)) (ev b r t ht U z) =
      pv μ (δ n n₁ a) b w p r y z - sg n₁ • bdL (pv μ a b w) p r y z := by sorry

alias «GlobalTheory».«EtC».«CupSpec».«pv_δ_left» := P2M_GlobalTheory_EtC_CupSpec_pv___left_df65c3a70c19
