-- Prove2me | Theorems.hex_f1.hex_91.Thm_WeilConjectures_Etale_tHens_mapped_maximal_comparison
-- name    : WeilConjectures.Etale.tHens_mapped_maximal_comparison
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:32.558155+00:00
-- url     : https://prove2.me/theorems/f1912a36-ad1e-5833-a91b-4daa12ed8260
-- title:
--   Henselizing $C[t]$ along $\mathfrak m_AC$ or $\mathfrak m_C$ gives the same ring
-- statement:
--   For a ring $A$ and an ideal $I$, $A\{t\}$ (Lean `THens A I`) denotes the henselization of the pair $(A[t],I[t]+(t))$, with $A\to A\{t\}$ (`tBase`). Let $A$ be a henselian local ring and $C$ a finite local $A$-algebra. Then $C\{t\}$ formed along $\mathfrak m_AC$ is isomorphic to $C\{t\}$ formed along $\mathfrak m_C$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.4 (tag 04GH), p. 414. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHens_mapped_maximal_comparison
    (A C : Type) [ringA : CommRing A] [henselA : HenselianLocalRing A]
    [ringC : CommRing C] [localC : IsLocalRing C] [algAC : Algebra A C]
    [finiteC : Module.Finite A C] :
    Nonempty (THens C ((maximalIdeal A).map (algebraMap A C)) ≃+*
      THens C (maximalIdeal C)) := by sorry
