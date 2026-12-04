-- Prove2me | Theorems.hex_e4.hex_08.Thm_Formalism_L2_G_Pend_sum_kap
-- name    : Formalism.L2.G.Pend.sum_kap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:49:39.732045+00:00
-- url     : https://prove2.me/theorems/e40875f6-8c09-5612-af81-979f4ac71c97
-- title:
--   Pend: sum kap
-- statement:
--   The Pend construction uses the sum kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L919-L928
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L919-L928

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (m₀ : ℕ) (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)

theorem Formalism.L2.G.Pend.sum_kap (j : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
    (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
    (v : X.Pl) (s : Fin (X.G.P.n' v)) (ho : IsOddPos s) :
    ((∑ t, nuOf (lamAt (lam v) s) t : ℕ) : ℤ) = (NN X.G.P.m X.t j : ℤ) * cMu X j v s - szMu X j v s := by sorry
