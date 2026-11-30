-- Prove2me | Theorems.hex_e6.hex_f0.Thm_GL2QFT_Circuits_shorDlog_bitProg_bennett_poly
-- name    : GL2QFT.Circuits.shorDlog_bitProg_bennett_poly
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T21:24:29.395713+00:00
-- url     : https://prove2.me/theorems/e6f06b15-e455-5f7f-9146-3f326412e17f
-- title:
--   Polynomial-time Bennett reversible compilation of SSA Boolean circuits into Clifford+T
-- statement:
--   Given any uniformly polynomial-time computable straight-line SSA Boolean circuit `(prog D k, outs D k)` operating on zero-initialized ancilla wires above `base D k` with disjoint output wires `[m D k, m D k + (outs D k).length)`, Bennett's uncomputation compiles it in polynomial time into a reversible Clifford+T circuit of length:
--   $$|c| \le 24\bigl(2|\mathrm{prog}| + |\mathrm{outs}|\bigr)$$
--   that XORs the evaluated Boolean outputs onto the target register while returning all scratch ancillas to $|0\rangle$.
--
--   This general compiler serves as the shared reversible arithmetic primitive for `shorDlog_gcdRecover_circuit`, `fq_powMul_and_exp_uniform`, and `fq2_powMul_and_exp_uniform`.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT QAlgorithms QAlgorithms.Complexity

namespace GL2QFT.Circuits

theorem shorDlog_bitProg_bennett_poly
    {P : FieldData → Prop} (m base totW : FieldData → ℕ → ℕ)
    (prog : ∀ D k, List (ℕ × ℕ × ℕ)) (outs : ∀ D k, List ℕ)
    (hvalid : ∀ D, P D → ∀ k,
      m D k + (outs D k).length ≤ base D k ∧
      (∀ w ∈ outs D k, w < base D k + (prog D k).length ∧
        ¬ (m D k ≤ w ∧ w < m D k + (outs D k).length)) ∧
      base D k + (prog D k).length ≤ totW D k ∧
      ∀ j (hj : j < (prog D k).length),
        (prog D k)[j].2.1 < base D k + j ∧
        ¬ (m D k ≤ (prog D k)[j].2.1 ∧ (prog D k)[j].2.1 < m D k + (outs D k).length) ∧
        (prog D k)[j].2.2 < base D k + j ∧
        ¬ (m D k ≤ (prog D k)[j].2.2 ∧ (prog D k)[j].2.2 < m D k + (outs D k).length))
    (hfProg : ∃ fProg : Str → Str, PolyTimeComputable fProg ∧
      ∀ D, P D → ∀ k,
        fProg (D.encData ++ encNat k) =
          encNat (m D k) ++ encNat (base D k) ++ encNat (totW D k) ++
            encNat (prog D k).length ++
            ((prog D k).flatMap fun g => encNat g.1 ++ encNat g.2.1 ++ encNat g.2.2) ++
            encNat (outs D k).length ++ ((outs D k).flatMap encNat)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ D, P D → ∀ k, ∃ c : List (Instr (totW D k)),
        f (D.encData ++ encNat k) = encNat (totW D k) ++ encLayer c ∧
        c.length ≤ 24 * (2 * (prog D k).length + (outs D k).length) ∧
        ∀ (q : Qubits (totW D k)),
          (∀ j, base D k ≤ j → j < base D k + (prog D k).length →
            ∀ hj : j < totW D k, q ⟨j, hj⟩ = false) →
          act (circUnitary c) (ket q) =
            ket (fun p : Fin (totW D k) =>
              if h : m D k ≤ p.val ∧ p.val < m D k + (outs D k).length then
                xor (q p)
                  (((prog D k).foldl
                    (fun (acc : ℕ × (ℕ → Bool)) (g : ℕ × ℕ × ℕ) =>
                      (acc.1 + 1, fun i => if i = acc.1 then
                        (if g.1 = 0 then false else if g.1 = 1 then true
                         else if g.1 = 2 then !acc.2 g.2.1
                         else if g.1 = 3 then xor (acc.2 g.2.1) (acc.2 g.2.2)
                         else acc.2 g.2.1 && acc.2 g.2.2) else acc.2 i))
                    (base D k, fun j => if hj : j < totW D k then q ⟨j, hj⟩ else false)).2
                    ((outs D k)[p.val - m D k]))
              else q p) := by sorry

end GL2QFT.Circuits
