-- Prove2me | Theorems.hex_f3.hex_b9.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:28.003452+00:00
-- url     : https://prove2.me/theorems/f3b91565-1e45-5735-ae50-02d9aa94b7c4
-- title:
--   P2 M Formalism Main Notions flip One Three Pf map smul  287dfc82e133: P2 M Formalism Main Notions flip One Three Pf map smul  287dfc82e133
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf map smul  287dfc82e133 construction uses the P2 M Formalism Main Notions flip One Three Pf map smul  287dfc82e133 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L50-L51

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133 {σ : Type*} (c : A) (f : MvPolynomial σ A) : map φ (c • f) = φ c • map φ f := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«map_smul'» := P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133
