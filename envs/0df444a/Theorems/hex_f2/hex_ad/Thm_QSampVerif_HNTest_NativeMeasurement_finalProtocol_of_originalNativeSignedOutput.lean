-- Prove2me | Theorems.hex_f2.hex_ad.Thm_QSampVerif_HNTest_NativeMeasurement_finalProtocol_of_originalNativeSignedOutput
-- name    : QSampVerif.HNTest.NativeMeasurement.finalProtocol_of_originalNativeSignedOutput
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-18T20:44:56.77095+00:00
-- url     : https://prove2.me/theorems/f2adb887-1def-588c-b5a9-39f91689675b
-- title:
--   Completeness and soundness from native signed-output bounds
-- statement:
--   Suppose the original native verification protocol has a PPT verifier, a QPT honest prover, the recorded clock and fitting conditions, and a signed-output soundness estimate. Assume the honest acceptance and output errors are both bounded by the explicit preparation-scale exponential. Then the same verifier and honest prover witness the completeness and soundness guarantees of Theorem 14.5.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFinal.lean#L10-L52

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
import Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376

set_option autoImplicit false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript

theorem QSampVerif.HNTest.NativeMeasurement.finalProtocol_of_originalNativeSignedOutput
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep Pstar : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hP : IsQPTProver Pstar) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (hHonest : ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      let ε := 4*Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (Pstar lam C) lam C none ≤ ε ∧
        tvDist (outDist V (Pstar lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε)
    {A : ℝ} (hSigned : ProtocolNativeSignedOutputBound V A) :
    ∃ (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover) (c : ℝ),
      V.IsPPT ∧ IsQPTProver Pstar ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V (Pstar lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V (Pstar lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V P lam C) (idealDist V P lam C) ≤ Real.exp (-(c * lam))) := by sorry
