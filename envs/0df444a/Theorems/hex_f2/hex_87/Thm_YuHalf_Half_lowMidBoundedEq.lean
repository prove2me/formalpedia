-- Prove2me | Theorems.hex_f2.hex_87.Thm_YuHalf_Half_lowMidBoundedEq
-- name    : YuHalf.Half.lowMidBoundedEq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-18T01:20:49.377663+00:00
-- url     : https://prove2.me/theorems/f2877ed2-603b-5a39-95f3-19c61c527177
-- title:
--   Equality cases of the half-order inequality on the certified radius |rho| <= R_old
-- statement:
--   Under the hypotheses of the half-order inequality at the certified radius $R_{old} = \sqrt{1 - ((11139/10000)^2 - 1)^2} \approx 0.97058140$, and for every interior correlation $0 < |\rho| \le R_{old}$, the equality $\Delta_\rho(f) = 0$ holds if and only if $f$ is a dictator or an anti-dictator. The uniqueness is strict: no other balanced function, and in particular no non-Boolean balanced bounded function, attains the bound.
-- source:
--   Google Research, symmetric-q-stability-lean v1.0.0 (arXiv:2612.11578): upstream browse/YuHalf/Spec.lean (statement vocabulary) and browse/QStab/Stage2/Assembly.lean (the certified (C) Theorem half at radius R_old).

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_98.hex_c9.Def_QStab_Spec

theorem YuHalf.Half.lowMidBoundedEq :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      YuHalf.Spec.IsBalanced f → YuHalf.Spec.IsBounded f → 0 < abs ρ → abs ρ ≤ QStab.Spec.R_old →
        (YuHalf.Spec.deficit ρ f = 0 ↔ YuHalf.Spec.IsDictator f) := by
  sorry
