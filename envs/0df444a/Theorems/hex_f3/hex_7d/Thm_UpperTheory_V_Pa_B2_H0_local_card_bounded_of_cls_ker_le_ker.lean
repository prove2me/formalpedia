-- Prove2me | Theorems.hex_f3.hex_7d.Thm_UpperTheory_V_Pa_B2_H0_local_card_bounded_of_cls_ker_le_ker
-- name    : UpperTheory.V.Pa.B2.H0_local_card_bounded_of_cls_ker_le_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:58:28.13482+00:00
-- url     : https://prove2.me/theorems/f37de57b-29d2-5a7e-ba1f-b42f2091ebcc
-- title:
--   B2: H0 local card bounded of cls ker le ker
-- statement:
--   The B2 construction uses the H0 local card bounded of cls ker le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/H0LocalCardBoundedOfClsKerLeKer.lean#L191-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/H0LocalCardBoundedOfClsKerLeKer.lean#L191-L247

import Definitions.hex_b1.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_InV
import Definitions.hex_62.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_H0LocalCardBoundedOfClsKerLeKer
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.V.Pa.B2.H0_local_card_bounded_of_cls_ker_le_ker :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (x : NP G0.frame n), ∃ C : ℕ, ∀ (G : Glob l L) (h : G.Hom G0) (e : ℕ) (D : Dat x.A (plOf G)), IsOd h x (x.Am e) D → ∀ v, Nat.card (H0 (D.Q (inV G v)).ρ) ≤ Nat.card x.K ^ C := by sorry
