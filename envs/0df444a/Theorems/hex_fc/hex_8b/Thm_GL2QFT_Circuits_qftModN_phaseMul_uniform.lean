-- Prove2me | Theorems.hex_fc.hex_8b.Thm_GL2QFT_Circuits_qftModN_phaseMul_uniform
-- name    : GL2QFT.Circuits.qftModN_phaseMul_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T20:36:46.535192+00:00
-- url     : https://prove2.me/theorems/fc8b25e5-d327-54a7-ac5b-18dc237af502
-- title:
--   Uniform polynomial-size controlled modular phase multiplication for QFT_N
-- statement:
--   Given uniformly polynomial-time computable $N(D)$ and $W(D)$ with $1 \le N(D) \le 2^{W(D)}$, a uniform polynomial-size Clifford+T circuit implements the diagonal phase map $|x, y\rangle \mapsto \exp(2\pi i x y / N(D)) |x, y\rangle$ for $(x, y) \in (\mathbb{Z}/N(D)\mathbb{Z})^2$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem qftModN_phaseMul_uniform
    {P : FieldData → Prop} (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c) :
    UniformlyImplementsOn P
      (fun D => appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))
      (fun D => appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))
      (fun D => Matrix.of fun (p' p : ZMod (N D) × ZMod (N D)) =>
        if p' = p then Complex.exp (2 * Real.pi * Complex.I * ((ZMod.val p.1 * ZMod.val p.2 : ℕ) : ℂ) / (N D : ℂ)) else 0) := by sorry

end Circuits
end GL2QFT
