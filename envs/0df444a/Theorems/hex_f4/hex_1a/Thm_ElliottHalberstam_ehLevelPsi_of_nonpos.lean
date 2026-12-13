-- Prove2me | Theorems.hex_f4.hex_1a.Thm_ElliottHalberstam_ehLevelPsi_of_nonpos
-- name    : ElliottHalberstam.ehLevelPsi_of_nonpos
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:28:13.598157+00:00
-- url     : https://prove2.me/theorems/f41a2a18-3ed1-55c8-9a2f-3b9fe019a8d7
-- title:
--   EH(θ) in the ψ form holds trivially for θ ≤ 0
-- statement:
--   For every $\theta \le 0$ the bound $EH_\psi(\theta)$ holds: for every $A > 0$ there is $C > 0$ with
--   $$\sum_{1 \le q \le x^\theta} E_\psi(x; q) \le \frac{C x}{(\log x)^A} \qquad (x > 2),$$
--   where $E_\psi(x;q) = \max_{(a,q)=1} |\psi(x;q,a) - \psi(x)/\varphi(q)|$. (For $\theta \le 0$ the sum has at most the term $q = 1$, which vanishes.)
--
--   _Role:_ disposes of the trivial range $\theta \le 0$ in the proof of Bombieri–Vinogradov.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Basic.lean#L186-L198

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.ehLevelPsi_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : EHLevelPsi θ := by sorry
