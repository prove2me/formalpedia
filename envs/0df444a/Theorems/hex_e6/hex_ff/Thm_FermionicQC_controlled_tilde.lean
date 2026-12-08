-- Prove2me | Theorems.hex_e6.hex_ff.Thm_FermionicQC_controlled_tilde
-- name    : FermionicQC.controlled_tilde
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:33.818562+00:00
-- url     : https://prove2.me/theorems/e6ff8bd8-df5a-58f3-82ab-39d823ad2870
-- title:
--   Sec. 4, controlled parity extensions (p. 7) — Controlled parity extensions: Λ(X)~ = Λ(X̃) and the circuit for Λ(σ̃ˣ)
-- statement:
--   If $U$ preserves the parity then so does $\Lambda(U)$. For every $X$ on $k$ qubits, $\widetilde{\Lambda(X)}=(\leftrightarrow)[0,1]\,\Lambda(\tilde X)\,(\leftrightarrow)[0,1]$ (the permutation of the control qubit and the parity qubit). $\Lambda(\tilde\sigma^x):|a,b,c\rangle\mapsto|a,b+a,c+a\rangle$; $\Lambda(\sigma^x)[1,2]=H[2]\Lambda(\sigma^z)[1,2]H[2]$; and $\Lambda(\tilde\sigma^x)[1,0,2]=\tilde H[0,2]\,\Lambda(\sigma^z)[1,2]\,\tilde H[0,2]$ on three qubits.
--
--   Differences from the source:
--   - reading: 'Λ(X)~ = Λ(X̃) (up to a permutation of the control qubit and the parity qubit)' → tildeOp (ctrl X) = swap[0,1] · ctrl (tildeOp X) · swap[0,1]; reason: the permutation is the transposition of qubits 0 and 1; the identity is exact
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 4, controlled parity extensions (p. 7)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4, controlled parity extensions (p. 7).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 4, controlled parity extensions** (p. 7). If `U` preserves the parity then so does `Λ(U)`;
`Λ(X)~ = Λ(X̃)` up to the permutation of the control qubit and the parity qubit (the qubit swap `(↔)[0,1]`);
`Λ(σ̃^x) : |a,b,c⟩ ↦ |a, b+a, c+a⟩`; `Λ(σ^x)[1,2] = H[2] Λ(σ^z)[1,2] H[2]`; and
`Λ(σ̃^x)[1,0,2] = H̃[0,2] Λ(σ^z)[1,2] H̃[0,2]`. -/
theorem controlled_tilde :
    (∀ (k : ℕ) (U : Op k), IsParityPreserving U → IsParityPreserving (ctrl U)) ∧
    (∀ (k : ℕ) (X : Op k), tildeOp (ctrl X) =
      qubitApply qswap ![(0 : Fin (k + 1 + 1)), 1] * ctrl (tildeOp X) * qubitApply qswap ![(0 : Fin (k + 1 + 1)), 1]) ∧
    (∀ a b c : Fin 2, ctrlSigmaXTilde *ᵥ Pi.single ![a, b, c] 1 = Pi.single ![a, b + a, c + a] 1) ∧
    qubitApply cnot ![(1 : Fin 3), 2] =
      qubitApply (op1 hadamard) ![(2 : Fin 3)] * qubitApply cz ![(1 : Fin 3), 2] *
        qubitApply (op1 hadamard) ![(2 : Fin 3)] ∧
    qubitApply ctrlSigmaXTilde ![(1 : Fin 3), 0, 2] =
      qubitApply hTilde ![(0 : Fin 3), 2] * qubitApply cz ![(1 : Fin 3), 2] * qubitApply hTilde ![(0 : Fin 3), 2] := by sorry

end FermionicQC
