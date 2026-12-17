-- Prove2me | Theorems.hex_e6.hex_54.Thm_ChachaPolyCt_Inst_envKept_of_frame
-- name    : ChachaPolyCt.Inst.envKept_of_frame
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:13.209944+00:00
-- url     : https://prove2.me/theorems/e6549f06-7fbd-58b3-890c-7f1adaedf8c4
-- title:
--   A write off the frozen statics keeps the environment
-- statement:
--   If `s.mem` has the permission and VM metadata of `s₀.mem` at every address, the same byte at every address outside a set `F`, `s.tpidrEl0 = s₀.tpidrEl0`, and no address of `F` is `FrozenStatic`, then `EnvKept s₀ s`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envKept_of_frame {s₀ s : State} {F : BitVec 64 → Prop}
    (hp : ∀ a, s.mem.perm a = s₀.mem.perm a) (hv : ∀ a, s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hb : ∀ a, ¬ F a → s.mem.read8 a = s₀.mem.read8 a) (htp : s.tpidrEl0 = s₀.tpidrEl0)
    (hF : ∀ a, F a → ¬ FrozenStatic a) : EnvKept s₀ s := by sorry
