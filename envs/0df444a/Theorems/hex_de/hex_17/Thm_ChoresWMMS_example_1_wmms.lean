-- Prove2me | Theorems.hex_de.hex_17.Thm_ChoresWMMS_example_1_wmms
-- name    : ChoresWMMS.example_1_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:27:42.158857+00:00
-- url     : https://prove2.me/theorems/de170e28-7226-5834-bb81-518e25e292fc
-- title:
--   Example 1: WMMS values and allocations for the two profiles of Table 1
-- statement:
--   This is Example 1 (Section 2.1, p. 6), for the two valuation profiles of Table 1 (p. 3). There are two agents with weights $w_1=1-\epsilon$ and $w_2=\epsilon$ and two items $e_1,e_2$. Let $0<\epsilon<\tfrac13$.
--
--   **Left profile.** Both agents have costs $v(e_1)=1-\epsilon$ and $v(e_2)=\epsilon$. Then WMMS coincides with proportionality,
--
--   $$\mathrm{WMMS}_1=1-\epsilon,\qquad \mathrm{WMMS}_2=\epsilon,$$
--
--   and the unique WMMS-fair allocation gives $e_1$ to $a_1$ and $e_2$ to $a_2$.
--
--   **Right profile.** Both agents have cost $\tfrac12$ for each item. Then
--
--   $$
--   \mathrm{WMMS}_1=(1-\epsilon)\min\Big\{\frac{v_1(\{e_1,e_2\})}{1-\epsilon},\frac{v_1(e_1)}{\epsilon}\Big\}=1,\qquad
--   \mathrm{WMMS}_2=\epsilon\min\Big\{\frac{v_2(\{e_1,e_2\})}{1-\epsilon},\frac{v_2(e_1)}{\epsilon}\Big\}=\frac{\epsilon}{1-\epsilon}.
--   $$
--
--   Giving both items to $a_1$ is WMMS-fair. Moreover, for every $\alpha$ with $\alpha\,\frac{\epsilon}{1-\epsilon}<\tfrac12$, every $\alpha$-WMMS allocation gives both items to $a_1$.
--
--   The last statement makes precise the paper's remarks. With $\alpha=1$ it shows that the WMMS allocation is unique. Since $\epsilon/(1-\epsilon)\to0$, it also shows that "if $\epsilon\to0$, any finite-approximate WMMS allocation would always allocate both items to $a_1$". Agents of negligible weight are not given chores, unlike under EF1, APS, CS or PROP1.
--
--   **Formalization Note.** Agents and items are `Fin 2`, with index `0` for $a_1$ and $e_1$. An allocation is a map `A : Fin 2 → Fin 2` from items to agents. The bound $\epsilon<\tfrac13$ is the paper's "sufficiently small"; it is needed both for the value of $\mathrm{WMMS}_1$ and for uniqueness.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Table 1 (p. 3) and Example 1 (Section 2.1, p. 6): WMMS_1 = 1, WMMS_2 = eps/(1-eps) for the right profile; WMMS coincides with PROP for the left profile; unique WMMS allocations; finite-approximate allocations give both items to a_1

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem example_1_wmms (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 3) :
    (WMMS (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)) 0 = 1 - ε ∧
     WMMS (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)) 1 = ε ∧
     ∀ A : Fin 2 → Fin 2,
       IsApproxWMMS (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)) 1 A ↔
         A 0 = 0 ∧ A 1 = 1) ∧
    (WMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) 0 = 1 ∧
     WMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) 1 = ε / (1 - ε) ∧
     IsApproxWMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) 1 (fun _ => 0) ∧
     ∀ (α : ℝ) (A : Fin 2 → Fin 2), α * (ε / (1 - ε)) < 1 / 2 →
       IsApproxWMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) α A →
         ∀ e, A e = 0) := by sorry

end ChoresWMMS
