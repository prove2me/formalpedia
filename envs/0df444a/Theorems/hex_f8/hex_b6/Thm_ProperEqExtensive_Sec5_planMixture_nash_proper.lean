-- Prove2me | Theorems.hex_f8.hex_b6.Thm_ProperEqExtensive_Sec5_planMixture_nash_proper
-- name    : ProperEqExtensive.Sec5.planMixture_nash_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:22:37.414591+00:00
-- url     : https://prove2.me/theorems/f8b63959-642d-5894-afbe-6bed3413d569
-- title:
--   No plan-mixture deviation ⇒ proper equilibrium
-- statement:
--   This result describes the local optima of the plan-mixture local search behind Theorem 5.7(3) (potential games, $\mathsf{PLS}$): there are no profitable unilateral plan-mixture deviations at a given $\eta$.
--
--   Let $\Gamma$ be an extensive-form game with sequence-form strategy sets $X_i\subset\mathbb R^{d_i}$. For each player $i$ fix a ranking $\pi_i$, which is a bijection of the sequences $\Sigma_i$ onto $\{0,\dots,d_i-1\}$, and fix pure plans $b_{i,\sigma}$, where $b_{i,\sigma}$ is a pure plan of player $i$ through the sequence $\sigma$. For $\eta>0$ the **plan mixture** is
--
--   $$
--   x_i(\eta)=\frac{\sum_{\sigma\in\Sigma_i}\eta^{\pi_i(\sigma)}\,b_{i,\sigma}}{\sum_{\sigma\in\Sigma_i}\eta^{\pi_i(\sigma)}}\in X_i .
--   $$
--
--   Say that $\eta$ admits **no plan-mixture deviation** if, for every player $i$ and every alternative ranking $\pi_i'$ and plans $b'_{i,\sigma}$ through $\sigma$,
--
--   $$
--   u_i\big(x_i'(\eta),x_{-i}(\eta)\big)\le u_i\big(x(\eta)\big),
--   $$
--
--   where $x_i'(\eta)$ is the plan mixture of $(\pi_i',b_i')$.
--
--   1. If $0<\eta\le 1/2$ admits no plan-mixture deviation, then $x(\eta)$ is a $2\eta$-sequentially proper equilibrium.
--   2. If there is $\eta_0>0$ such that every $\eta\in(0,\eta_0)$ admits no plan-mixture deviation, then the pure profile that plays, for each player $i$, the plan $b_{i,\sigma}$ of the top-ranked sequence ($\pi_i(\sigma)=0$) is a normal-form proper equilibrium.
--
--   In a potential game the unilateral utility differences equal the potential differences. A local maximum of the potential over plan-mixture profiles, in the neighborhood given by unilateral changes of one player's $(\pi_i,b_i)$, therefore has no plan-mixture deviation. Part 1 thus certifies local optima at a fixed $\eta$. Part 2 certifies symbolic local optima, those that stay locally optimal for all small $\eta$, and gives an exact proper equilibrium, which is the output of the $\mathsf{PLS}$ algorithm of Theorem 5.7(3).
--
--   **Formalization Note** Utilities are the sequence-form multilinear `EFG.U`; normal-form properness is `EFG.IsNFProperEqPoint`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF pp. 17-18), Lemma 4.1 and Theorem 4.2 (PDF pp. 11-12); framework of Anagnostides et al. [2025]. Uses Sec5.planMixture_seqProperBR, Sec5.planMixture_improve, theorem_4_2.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem planMixture_nash_proper (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ) :
    (∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      (∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
        (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
        Γ.U i (Function.update
            (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) i
            (fun τ => (∑ σ, η ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, η ^ (π' σ : ℕ))) ≤
          Γ.U i (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) →
      Γ.IsEpsSeqProperEq (2 * η)
        (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) ∧
    (∀ η0 : ℝ, 0 < η0 →
      (∀ η : ℝ, 0 < η → η < η0 →
        ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
          (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
          Γ.U i (Function.update
              (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) i
              (fun τ => (∑ σ, η ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, η ^ (π' σ : ℕ))) ≤
            Γ.U i (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) →
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩))) := by sorry

end ProperEqExtensive.Sec5
