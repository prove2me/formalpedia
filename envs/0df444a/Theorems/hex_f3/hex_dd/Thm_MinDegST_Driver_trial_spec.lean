-- Prove2me | Theorems.hex_f3.hex_dd.Thm_MinDegST_Driver_trial_spec
-- name    : MinDegST.Driver.trial_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:11.146959+00:00
-- url     : https://prove2.me/theorems/f3dd7f70-05b3-5bba-8aad-e37848867bc5
-- title:
--   One trial of a degree threshold
-- statement:
--   One trial of a threshold $k$ ends within its cost bound and either holds a spanning tree of maximum degree at most $k+1$ (status 1), or has status 0, in which case there is no spanning tree of degree at most $k$ in the sense of the hypothesis predicate.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem trial_spec {Vo k J0 : ℕ} {q : Par} {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp q Vo Has) (hq : Static q σ) (hk : k < q.n) (h20 : σ 20 = k)
    (hJ : J0 + q.J1 ≤ q.Jmax) (h23 : σ 23 = (q.BL + J0 * (q.V + 1) : ℕ))
    (hz : ∀ a, q.BL + J0 * (q.V + 1) ≤ a → σ a = 0)
    (hQ : ∀ t σ', t ≤ q.Ctrial → (∀ a, KeepT q a → σ' a = σ a) →
      (∃ J, J ≤ J0 + q.J1 ∧ σ' 23 = ((q.BL + J * (q.V + 1) : ℕ) : ℤ) ∧
        ∀ a, q.BL + J * (q.V + 1) ≤ a → σ' a = 0) →
      ((σ' 22 = 1 ∧ ∃ F, Good q.n q.E k F ∧ F.length + 1 = q.n ∧ σ' 21 = (F.length : ℤ) ∧
          EMem σ' q.FC F) ∨ (σ' 22 = 0 ∧ ¬ Has k)) → Q t σ') :
    Runs Vo (trial q.P1 q.P2) σ Q := by
  sorry

end MinDegST.Driver
