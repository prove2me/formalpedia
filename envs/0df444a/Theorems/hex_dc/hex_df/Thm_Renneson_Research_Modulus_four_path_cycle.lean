-- Prove2me | Theorems.hex_dc.hex_df.Thm_Renneson_Research_Modulus_four_path_cycle
-- name    : Renneson.Research.Modulus.four_path_cycle
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.074986+00:00
-- url     : https://prove2.me/theorems/dcdf7a22-2aae-5fa9-8263-dcd422f471bc
-- title:
--   Four consecutive doubling labels lie in a doubling-stable subset
-- statement:
--   Let $N\ge 1$ be an integer (`NeZero N`) and let $A\subseteq\mathbb{Z}/N\mathbb{Z}$ be a finite set with $N<2^{|A|}$. Assume:
--
--   - $A$ is *valid* (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$;
--   - doubling is injective on $A$ (`DoubleInj`): $x+x=y+y$ with $x,y\in A$ implies $x=y$;
--   - for some $g\in\mathbb{Z}/N\mathbb{Z}$ the four elements $g,\ 2g,\ 4g,\ 8g$ all belong to $A$ and are pairwise distinct.
--
--   **Theorem.** There is a subset $C\subseteq A$ such that
--
--   $$|C|\ge 4\qquad\text{and}\qquad \{x+x : x\in C\}=C.$$
--
--   So doubling maps $C$ onto itself, hence permutes it. In the proof $C$ is the doubling orbit $\{2^kg : k\ge 0\}$, all of whose members lie in $A$. No hypothesis on the size of $A$ beyond $N<2^{|A|}$, and none on the order of $g$ or the factorization of $N$, is needed.
--
--   Role: Lemma 3.1 together with the first step of Section 3.5. The extension step of Sections 3.1–3.4 shows that $16g$ is again in $A$; in the formalization the alternative $16g=0\notin A$, allowed in the paper's statement $16g\in A\cup\{0\}$, is already excluded at this step. Iterated along the orbit, it forces the orbit of $g$ to return, giving a cycle inside $A$. The stable set is consumed by `Orbit.Stable.basic`, the shortest-word argument of Section 3.5, which yields a basic form whenever four consecutive distinct labels occur at a center.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.four_path_cycle` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalReduction/Extension.lean#L91-L120

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

namespace Path

variable [NeZero N]

end Path

theorem four_path_cycle [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∃ C ⊆ A, 4 ≤ C.card ∧ C.image (fun x => x+x) = C := by sorry
end Research.Modulus

end Renneson
