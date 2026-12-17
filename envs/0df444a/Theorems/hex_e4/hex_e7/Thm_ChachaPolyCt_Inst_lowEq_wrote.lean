-- Prove2me | Theorems.hex_e4.hex_e7.Thm_ChachaPolyCt_Inst_lowEq_wrote
-- name    : ChachaPolyCt.Inst.lowEq_wrote
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:01.267404+00:00
-- url     : https://prove2.me/theorems/e4e7690c-76ac-52db-a286-a82b8b572f3f
-- title:
--   Writes on a common footprint keep low equivalence once the footprint is secret
-- statement:
--   If `LowEq S s₁ s₂`, register files `r₁`, `r₂` agree on every non-secret register, and `Wrote A s₁.mem m₁` and `Wrote A s₂.mem m₂`, then for every `x`, the states `{ s₁ with regs := r₁, mem := m₁, pc := x }` and `{ s₂ with regs := r₂, mem := m₂, pc := x }` are low-equivalent for `S` with its secret memory enlarged by `A` (`{ S with mem := fun a => S.mem a ∨ A a }`).
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.lowEq_wrote {S : Secrets} {A : BitVec 64 → Prop} {s₁ s₂ : State}
    (h : Arm64Ct.LowEq S s₁ s₂) (r₁ r₂ : RegFile) (m₁ m₂ : Memory) (x : BitVec 64)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i)
    (w₁ : Arm64Ct.Wrote A s₁.mem m₁) (w₂ : Arm64Ct.Wrote A s₂.mem m₂) :
    Arm64Ct.LowEq { S with mem := fun a => S.mem a ∨ A a }
      { s₁ with regs := r₁, mem := m₁, pc := x } { s₂ with regs := r₂, mem := m₂, pc := x } := by sorry
