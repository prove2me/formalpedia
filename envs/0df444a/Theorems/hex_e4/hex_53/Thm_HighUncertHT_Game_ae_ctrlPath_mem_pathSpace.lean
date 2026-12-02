-- Prove2me | Theorems.hex_e4.hex_53.Thm_HighUncertHT_Game_ae_ctrlPath_mem_pathSpace
-- name    : HighUncertHT.Game.ae_ctrlPath_mem_pathSpace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:56:53.686355+00:00
-- url     : https://prove2.me/theorems/e4538915-7991-569f-a611-6de2dbf17cc7
-- title:
--   Admissible control paths lie in $(\Pi^n\times\mathbb R^L_+)^{\mathbb N}$ almost surely
-- statement:
--   Fix the $n$-th system of the model, with $L$ job types and uncertainty classes $\Pi^{\ell n}$ of probability distributions on $[0,\infty)$. Let $a^n$ be an admissible control of the adversary: at every arrival epoch $k/n$ it chooses, as a measurable function of the past job sizes $J^n_1,\dots,J^n_{k-1}$, distributions $\pi^{\ell n}_k\in\Pi^{\ell n}$, and the size vector $J^n_k$ is then drawn from $\bigotimes_{\ell}\pi^{\ell n}_k$ given the past.
--
--   **Claim.** Almost surely, the sample path of the control lies in the paper's path space,
--
--   $$
--   \underline a^n=(\pi^n_k,J^n_k)_{k\ge1}\in(\Pi^n\times\mathbb R^L_+)^{\mathbb N},
--   $$
--
--   that is, for every $k\ge1$ and every type $\ell$, $\pi^{\ell n}_k\in\Pi^{\ell n}$ and $J^{\ell n}_k\ge0$.
--
--   The admissibility conditions on scheduling strategies (Lip(Sim) effort paths, nonnegativity (9), work conservation (12), causality (13)) are only imposed on this path space, so this fact is what lets one apply them to the random path $a^n(\omega)$ inside expectations, as in the proof of Theorem 1 (§4.1).
--
--   **Formalization Note** The control is encoded in feedback form (`AdversaryControl`), its law is the Ionescu–Tulcea measure `Kernel.trajMeasure` on job-size sequences $\omega:\mathbb N\to\mathbb R^L$ with a dummy coordinate $\omega_0$, and `ctrlPath` is the 0-based sample path $i\mapsto(\pi_{i+1},J_{i+1})$; `pathSpace S n` is the subset of control paths whose distributions lie in the classes and whose sizes are nonnegative.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High-Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, §2.1.2, pp. 6–7, conditions (5)–(7) and the definition of the path space $(\Pi^n\times\mathbb R^L_+)^{\mathbb N}$ on p. 7

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control

namespace HighUncertHT.Game

open MeasureTheory

/-- Under the law of an admissible control, the sample path of the control lies in the paper's
path space `𝒜̲ⁿ = (Πⁿ × ℝ^L_+)^ℕ` almost surely: the chosen distributions are in the uncertainty
classes and the job sizes are nonnegative. -/
theorem ae_ctrlPath_mem_pathSpace {L : ℕ} (S : Setting L) (n : ℕ) (f : AdversaryControl S n) :
    ∀ᵐ ω ∂f.law, f.ctrlPath ω ∈ pathSpace S n := by sorry

end HighUncertHT.Game
