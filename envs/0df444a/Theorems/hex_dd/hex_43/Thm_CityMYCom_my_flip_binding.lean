-- Prove2me | Theorems.hex_dd.hex_43.Thm_CityMYCom_my_flip_binding
-- name    : CityMYCom.my_flip_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:35.608478+00:00
-- url     : https://prove2.me/theorems/dd43f72b-2105-53a2-be3a-15fa942fa7e5
-- title:
--   Binding of the converted commitment from single-copy pseudorandomness
-- statement:
--   Apply the Hhan–Morimae–Yamakawa flavor conversion to the Morimae–Yamakawa commitment of a state generator $k\mapsto\varphi_k\in\mathbb{C}^d$. For every binding attack $A=(\tau,U)$ on the converted commitment, the auxiliary-restoring binding amplitude satisfies
--   $$\bigl|\langle\psi'_1\otimes\tau|(1\otimes U)|\psi'_0\otimes\tau\rangle\bigr|\le\mathrm{Adv}^{\mathrm{prs}}_{G,1}(\mathrm{had}(A,1))+\mathrm{Adv}^{\mathrm{prs}}_{G,1}(\mathrm{had}(A,i)),$$
--   where $\mathrm{had}(A,\omega)$ are the fixed Hadamard-test distinguishers. Only the auxiliary-restoring amplitude is bounded. It is at most the square root of the honest-binding advantage, and this statement does not bound the full honest-binding advantage.
-- source:
--   Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369; Hhan–Morimae–Yamakawa, EUROCRYPT 2023, https://eprint.iacr.org/2022/1375

import Mathlib
import Definitions.hex_6a.hex_8f.Def_CityMYCom

namespace CityMYCom

open scoped BigOperators Matrix ComplexOrder
open CityQCom CityPRS

/-- **Computational binding of the converted commitment from PRS** (Morimae–Yamakawa commitment
followed by the Hhan–Morimae–Yamakawa flavor conversion). For a valid state generator `G` with
`d ≥ 1` and nonempty key set and every valid binding attack `A` on `flip (myCom G)`, the
auxiliary-restoring binding amplitude is at most the sum of the one-copy PRS advantages of the
two fixed Hadamard-test distinguishers.
Only the auxiliary-restoring amplitude is bounded; it is at most
`√(bindAdv (flip (myCom G)) A)`, and this theorem does not bound the full honest-binding
advantage. -/
theorem my_flip_binding {K : Type} [Fintype K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : StateGen K d) (hG : G.IsValid) (A : BindAttack (Fin d)) (hA : A.IsValid) :
    ‖restoreAmp (flip (myCom G)) A‖ ≤
      prsAdv G 1 (liftOne (hadEffect A 1)) + prsAdv G 1 (liftOne (hadEffect A Complex.I)) := by
  sorry

end CityMYCom
