-- Prove2me | Theorems.hex_fd.hex_ff.Thm_AgnosticTNS_Aux_PRS_product_states_mem
-- name    : AgnosticTNS.Aux.PRS.product_states_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:48.841714+00:00
-- url     : https://prove2.me/theorems/fdff0c85-cd0a-5273-8f81-921bb3a145d3
-- title:
--   Product states, in particular $|0\rangle^{\otimes n}$, lie in $S_d(G,\chi)$ for every $G$ and $\chi\ge1$
-- statement:
--   Every normalised product state lies in every tensor network class of Definition 2.1 of Caro–McHugh–Strelchuk, for every bond dimension bound $\chi\ge1$.
--
--   Let $G=([n],E)$ be any graph and $\chi\ge1$.
--
--   1. If $f_1,\dots,f_n:[d]\to\mathbb C$ are such that $\psi_{i_1,\dots,i_n}=\prod_v f_v(i_v)$ is normalised, then $\psi\in S_d(G,\chi)$.
--   2. In particular (for $d\ge1$), the computational basis state $|0\rangle^{\otimes n}$ lies in $S_d(G,\chi)$.
--
--   Item 2 is the default output returned by the learners (e.g. Algorithm 1 when a tomography call obtains too few successful postselection outcomes, proof of Corollary 3.7). The item shows this default output is always an admissible tensor network state. It also gives $\mathrm{OPT}_{G,\chi}(\rho)\ge\langle0^n|\rho|0^n\rangle$.
--
--   **Formalization Note** $S_d(G,\chi)$ is the platform definition `AgnosticTNS.TNSchi`. The basis state $|0\rangle^{\otimes n}$ is the indicator of the all-zero configuration.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Definition 2.1 and the paragraph after it, p.12; proof of Corollary 3.7 (default output |0⟩^{⊗n}), p.24

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
open AgnosticTNS

namespace AgnosticTNS.Aux.PRS

theorem product_states_mem {n : ℕ} (d χ : ℕ) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (f : Fin n → Fin d → ℂ) (hf : ∑ x : Fin n → Fin d, ‖∏ v, f v (x v)‖ ^ 2 = 1) :
    (fun i => ∏ v, f v (i v)) ∈ TNSchi d G χ ∧
    (∀ (hd : 0 < d), (fun i : Fin n → Fin d => if i = (fun _ => ⟨0, hd⟩) then (1 : ℂ) else 0) ∈
      TNSchi d G χ) := by sorry

end AgnosticTNS.Aux.PRS
