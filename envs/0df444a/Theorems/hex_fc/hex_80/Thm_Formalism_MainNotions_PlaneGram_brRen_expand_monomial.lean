-- Prove2me | Theorems.hex_fc.hex_80.Thm_Formalism_MainNotions_PlaneGram_brRen_expand_monomial
-- name    : Formalism.MainNotions.PlaneGram.brRen_expand_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:10.610297+00:00
-- url     : https://prove2.me/theorems/fc802992-7bcb-5357-87a4-8b8c19641545
-- title:
--   Plane Gram: br Ren expand monomial
-- statement:
--   The Plane Gram construction uses the br Ren expand monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L28-L31

import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.MainNotions.PlaneGram.brRen_expand_monomial (P : ℕ) (s : Fin r →₀ ℕ) (c : K) :
    brRen K r (expand P (monomial s c)) = C c * monoL (K := K) (fun a => P * s a) := by sorry
