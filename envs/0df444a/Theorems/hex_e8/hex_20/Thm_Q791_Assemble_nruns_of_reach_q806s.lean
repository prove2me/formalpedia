-- Prove2me | Theorems.hex_e8.hex_20.Thm_Q791_Assemble_nruns_of_reach_q806s
-- name    : Q791.Assemble.nruns_of_reach_q806s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:18.853039+00:00
-- url     : https://prove2.me/theorems/e820066b-b510-5c59-b316-b83bc868ad93
-- title:
--   Q791.Assemble.nruns_of_reach_q806s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.Assemble`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem nruns_of_reach_q806s {k : State → State} {W : Type} {s₁ s₂ : State} {SO : Secrets}
--       {Post : W → State → State → Prop}
--       (h : Q789.Reach k (pair s₁ s₂) (pair s₁ s₂) (fun S' => (∀ b, ImageLoaded (S' b)) ∧
--         ∃ w : W, LowEq SO (S' false) (S' true) ∧
--           ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
--             Post w (pair s₁ s₂ b) (S' b))) :
--       ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (Q789.NStop s₁) s₁ s₁' tr₁ ∧
--         RunTo (kernelProgram k) (Q789.NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
--         ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
--         ∃ w, LowEq SO s₁' s₂' ∧
--           (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post w s₁ s₁') ∧
--           (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post w s₂ s₂')
--   ```
--
--   **Definitions.** The statement is written with `Q789.NStop`, `Q789.Reach` and `Q791.Assemble.pair` (definitions bundle `Q806S000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.glueOpenOk_of_heapOk_errOk`, `ChachaPolyCt.glueSealOk_of_heapOk_errOk` and `Q791.XOpen.glueOpen_xchacha_of_q806s` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000

section

open Arm64 ChachaPolyCt

namespace Q791.Assemble

theorem nruns_of_reach_q806s {k : State → State} {W : Type} {s₁ s₂ : State} {SO : Secrets}
    {Post : W → State → State → Prop}
    (h : Q789.Reach k (pair s₁ s₂) (pair s₁ s₂) (fun S' => (∀ b, ImageLoaded (S' b)) ∧
      ∃ w : W, LowEq SO (S' false) (S' true) ∧
        ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
          Post w (pair s₁ s₂ b) (S' b))) :
    ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (Q789.NStop s₁) s₁ s₁' tr₁ ∧
      RunTo (kernelProgram k) (Q789.NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
      ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ w, LowEq SO s₁' s₂' ∧
        (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post w s₁ s₁') ∧
        (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post w s₂ s₂') := by
  sorry

end Q791.Assemble
end
