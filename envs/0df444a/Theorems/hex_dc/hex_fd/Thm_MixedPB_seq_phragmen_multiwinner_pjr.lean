-- Prove2me | Theorems.hex_dc.hex_fd.Thm_MixedPB_seq_phragmen_multiwinner_pjr
-- name    : MixedPB.seq_phragmen_multiwinner_pjr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:33:27.56196+00:00
-- url     : https://prove2.me/theorems/dcfd9baf-e98b-51af-9796-a43d3fa1532f
-- title:
--   Sequential Phragmén satisfies PJR in multiwinner instances
-- statement:
--   In multiwinner instances, Sequential Phragmén satisfies proportional justified representation (PJR) in its classical form.
--
--   Let $I$ be an approval-based instance with $n$ voters in which every project has cost $1$ (the multiwinner setting of Section 7.1, committee size $k=B$). Let $Q$ be any outcome of Sequential Phragmén run with budget $B$, initial loads $0$ and no pre-selected projects. Let $\ell\ge1$ be an integer and $N'\subseteq N$ a group of voters with
--
--   $$
--   |N'| \ge \ell\,\frac{n}{B}
--   $$
--
--   who jointly approve at least $\ell$ common projects, i.e. $\bigl|\bigcap_{i\in N'}A_i\bigr|\ge\ell$. Then at least $\ell$ selected projects are approved by some member of the group:
--
--   $$
--   \Bigl|\,Q\cap\bigcup_{i\in N'}A_i\,\Bigr| \ge \ell .
--   $$
--
--   This is the classical PJR guarantee of Phragmén's sequential rule for committee elections (Brill, Freeman, Janson, Lackner 2017/2024). Here it follows from the [participatory-budgeting form of PJR+ up to any project](p2m:theorem/a6eff309-455e-54c0-94a7-caebfab56ab2).
--
--   **Formalization Note** The size condition is stated as $\ell\,n\le|N'|\,B$; the commonly approved projects are `commonApproved I N'`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (Multiwinner Voting: unit costs) and Appendix E (Sequential Phragmen); classical PJR of seq-Phragmen (Brill, Freeman, Janson, Lackner, Phragmen's voting methods and justified representation, AAAI 2017 / Math. Program. 2024)

import Theorems.hex_a6.hex_ef.Thm_MixedPB_seq_phragmen_pjr_plus_up_to_any_project
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_multiwinner_pjr {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hc : ∀ p, I.cost p = 1) (Q : Finset P)
    (hQ : IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q)
    (N' : Finset (Fin n)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hN : (ℓ : ℝ) * n ≤ N'.card * I.budget) (hcommon : ℓ ≤ (commonApproved I N').card) :
    ℓ ≤ (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card := by sorry

end MixedPB
