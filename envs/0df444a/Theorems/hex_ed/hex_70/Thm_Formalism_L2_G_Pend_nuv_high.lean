-- Prove2me | Theorems.hex_ed.hex_70.Thm_Formalism_L2_G_Pend_nuv_high
-- name    : Formalism.L2.G.Pend.nuv_high
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:10:05.871483+00:00
-- url     : https://prove2.me/theorems/ed70d955-d0fe-5c7f-a937-d257cea4a51d
-- title:
--   Pend: nuv high
-- statement:
--   The Pend construction uses the nuv high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L805-L811
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L805-L811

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
open MvPolynomial Formalism.GradedWeylDivisibility
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
variable (j m₀ : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
  (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
  (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
variable (φ : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf →ₐ[X.G.Kf] DA X Kc j)
  (hφ : ∀ v s a t, φ (MvPolynomial.X ⟨v, (s, (a, t))⟩) = ySub X Kc j v s (Fin.cast hm a) (Fin.cast hm t))

theorem Formalism.L2.G.Pend.nuv_high (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (i : ℕ) (h : ¬ i < X.G.P.m + 1)
    (h2 : i + 1 ≤ NN X.G.P.m X.t (j + 1)) :
    X.nuv v (j + 1) s (i + 1) = -X.Fl.w v ((i - (X.G.P.m + 1)) / (X.Fl.t + 1) + 1) s + X.Fl.w v (j + 1) s := by sorry
