-- Prove2me | Theorems.hex_f3.hex_09.Thm_MFInterchange_lemma_D8_box_path
-- name    : MFInterchange.lemma_D8_box_path
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:13:05.669063+00:00
-- url     : https://prove2.me/theorems/f3095d6b-bed7-5a89-86e7-c75fa1bfc8f0
-- title:
--   Legal one-box paths staying inside the row box of the endpoints
-- statement:
--   For any two Young diagrams $\lambda,\mu\in\Omega_{n,d}$ there is a legal path of one-box moves $\lambda=\eta_0,\eta_1,\dots,\eta_\ell=\mu$ such that every intermediate diagram has row lengths between those of the endpoints:
--   $$\min(\lambda_i,\mu_i)\le(\eta_j)_i\le\max(\lambda_i,\mu_i)\quad\text{for all }i,j.$$
--   Proof idea: repeatedly remove a maximal-weight cell of $\eta\setminus\mu$ and add a minimal-weight cell of $\mu\setminus\eta$; this keeps $\lambda\cap\mu\subseteq\eta\subseteq\lambda\cup\mu$ and strictly decreases $|\eta\setminus\mu|$.

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- Legal paths inside the box: any two diagrams `λ, μ ∈ Ω_{n,d}` are joined by a legal path all
of whose diagrams have every row length between the corresponding row lengths of `λ` and `μ`. -/
theorem lemma_D8_box_path {d n : ℕ} (lam μ : Omega d n) :
    ∃ (ℓ : ℕ) (η : ℕ → Omega d n), η 0 = lam ∧ η ℓ = μ ∧ IsLegalPath η ℓ ∧
      ∀ j ≤ ℓ, ∀ i : Fin d, min (rows lam i) (rows μ i) ≤ rows (η j) i ∧
        rows (η j) i ≤ max (rows lam i) (rows μ i) := by sorry

end MFInterchange
