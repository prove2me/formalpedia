-- Prove2me | Theorems.hex_f9.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_cap_pair
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cap_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:16.418388+00:00
-- url     : https://prove2.me/theorems/f9b7c520-aa97-5801-ad02-d2d4fc2fb6b6
-- title:
--   Pf: cap pair
-- statement:
--   The Pf construction uses the cap pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L385-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L385-L402

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.cap_pair (p : ℕ) {s r : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (rz ry : Fin s → Fin (r + 1) → ℕ) {A : ℕ}
    {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} (lam : Fin r → ℤ) (jp : ℕ)
    (h : IsChain (kLetters A (fun i => coarseA p S (digitBlock rz ry) i) (fun i => coarseC p S aTop (digitBlock rz ry) i)) mu)
    (l : ℕ) (hl : l ≤ s) :
    cap p S (pairBlock S rz ry (fun i => coarseA p S (digitBlock rz ry) i) mu lam jp) l = S.A0 p - A + pairC mu l := by sorry
