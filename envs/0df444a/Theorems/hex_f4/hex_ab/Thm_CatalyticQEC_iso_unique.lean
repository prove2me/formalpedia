-- Prove2me | Theorems.hex_f4.hex_ab.Thm_CatalyticQEC_iso_unique
-- name    : CatalyticQEC.iso_unique
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:50.133621+00:00
-- url     : https://prove2.me/theorems/f4ab82b7-3904-5fad-8b1c-a3d0d69c4c96
-- title:
--   Uniqueness of iso(V) (Remark, p. 6) — iso(V) = V ∩ V^⊥ for every decomposition; symp(V) is not unique
-- statement:
--   For every subspace $V$ and every decomposition of Theorem 1.1 (a symplectic basis $(u_i,v_i)$, $c,\ell$ with $2c+\ell=\dim V$, $c+\ell\le n$, $\mathrm{span}\{u_0..u_{c+\ell-1},v_0..v_{c-1}\}=V$): $\mathrm{iso}(V)=\mathrm{span}\{u_c,\dots,u_{c+\ell-1}\}=V\cap V^\perp$, so it is the same for every decomposition. In contrast, when $c\ge1$ and $\ell\ge1$, replacing $v_0$ by $v_0'=v_0+u_c$ gives $S'=\mathrm{span}\{u_0..u_{c-1},v_0+u_c,v_1..v_{c-1}\}$, which is again symplectic, satisfies $S'\cap\mathrm{iso}(V)=0$ and $S'+\mathrm{iso}(V)=V$, and differs from $\mathrm{symp}(V)$.
--
--   Differences from the source:
--   - reading: "the space iso(V) is unique, given V" → for every Theorem 1.1 decomposition, span{u_c, …, u_{c+ℓ−1}} = V ∩ V^⊥; reason: uniqueness made concrete as equality with the radical, which depends on V only
--   - reading: "symp(V) is not [unique]. For instance, replacing v_1 by v′_1 = v_1 + u_{c+1} … does not change its symplectic property" → under c ≥ 1 and ℓ ≥ 1, the modified span is symplectic, a complement of iso(V) in V, and ≠ symp(V); reason: the example needs v_1 and u_{c+1} to exist (c ≥ 1, ℓ ≥ 1); "not unique" is shown by S′ ≠ symp(V)
--   - encoding: v_1 + u_{c+1} (1-based) → v i₀ + u i_c with (i₀ : ℕ) = 0, (i_c : ℕ) = c; reason: 0-based indices given as Fin n witnesses
-- source:
--   arXiv:quant-ph/0608027v2, Uniqueness of iso(V) (Remark, p. 6), p. 6

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Remark after Theorem 1.1 (p. 6).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Remark** (p. 6). For every decomposition of Theorem 1.1, `iso(V) = span{u_c, …, u_{c+ℓ-1}}` is the
radical `V ∩ V^⊥`, so it does not depend on the decomposition; `symp(V)` does: when `c ≥ 1` and `ℓ ≥ 1`,
replacing `v_0` by `v_0 + u_c` (0-based; the paper's `v'_1 = v_1 + u_{c+1}`) gives another symplectic
complement of `iso(V)` in `V`, different from `symp(V)`. -/
theorem iso_unique (n : ℕ) (V : Submodule (ZMod 2) (SympVec (Fin n)))
    (u v : Fin n → SympVec (Fin n)) (c ℓ : ℕ) (hb : IsSymplecticBasis u v)
    (hdim : 2 * c + ℓ = Module.finrank (ZMod 2) V) (hn : c + ℓ ≤ n)
    (hV : Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c + ℓ} ∪ v '' {i | (i : ℕ) < c}) = V) :
    Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) = iso V ∧
    ∀ i₀ i_c : Fin n, (i₀ : ℕ) = 0 → (i_c : ℕ) = c → 1 ≤ c → 1 ≤ ℓ →
      IsSymplecticSubspace (Submodule.span (ZMod 2)
          (u '' {i | (i : ℕ) < c} ∪ {v i₀ + u i_c} ∪ v '' {i | 1 ≤ (i : ℕ) ∧ (i : ℕ) < c})) ∧
      Submodule.span (ZMod 2)
          (u '' {i | (i : ℕ) < c} ∪ {v i₀ + u i_c} ∪ v '' {i | 1 ≤ (i : ℕ) ∧ (i : ℕ) < c}) ⊓
        Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) = ⊥ ∧
      Submodule.span (ZMod 2)
          (u '' {i | (i : ℕ) < c} ∪ {v i₀ + u i_c} ∪ v '' {i | 1 ≤ (i : ℕ) ∧ (i : ℕ) < c}) ⊔
        Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) = V ∧
      Submodule.span (ZMod 2)
          (u '' {i | (i : ℕ) < c} ∪ {v i₀ + u i_c} ∪ v '' {i | 1 ≤ (i : ℕ) ∧ (i : ℕ) < c}) ≠
        Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c} ∪ v '' {i | (i : ℕ) < c}) := by sorry

end CatalyticQEC
