-- Prove2me | Theorems.hex_f5.hex_10.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativeOriginalGraphProfile_of_lowTail
-- name    : QSampVerif.HNTest.NativeMeasurement.protocolNativeOriginalGraphProfile_of_lowTail
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-19T10:56:30.915285+00:00
-- url     : https://prove2.me/theorems/f510857c-0f5b-5c28-b8bc-392ecdc80dd7
-- title:
--   Low-tail estimates imply local graph profile bounds
-- statement:
--   For the original graph-state reading procedure, assume the two low-tail bounds on the admitted and normalized source rows. The theorem turns these bounds into a local centered profile estimate for each output arm, using the actual recorded source and output readout.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalGraphProfileLowTail.lean#L49-L888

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

import Definitions.hex_b4.hex_22.Def_CVQC_GraphState_d34638edfd
import Definitions.hex_de.hex_d2.Def_CVQC_GraphState_e397f42afe
import Definitions.hex_56.hex_a5.Def_CVQC_GraphState_9fc9e224e6

set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 14600
set_option cleanup.letToHave false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RealCompilerLayout
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape protocolPreparationJobs protocolPreparationCoinSlots commonInput TargetCircuit.encode

attribute [local irreducible] NativeFixedTranscript.Path protocolNativeGraphOriginalRecordedOutput
  mbqcPlanEdgeRounds protocolNativeOriginalGraph_geometryRoster

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

theorem QSampVerif.HNTest.NativeMeasurement.protocolNativeOriginalGraphProfile_of_lowTail
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    {beforeCCZ : ClassicalVerifier} {setup config encodeSource bank context : Str → Str}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource pubFamily)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Question 9)
    (T : Finset (Fin (K lam C))) (hT : T.card < 8*protocolScale lam C.encode.length)
    (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9)
    :
    let width := (compiledTargetCircuit lam C).outW.length
    let target := (compiledTargetCircuit lam C).outputDist
    let μ := protocolScale lam C.encode.length
    let d := 8*μ
    let checks := protocolNativeCheckedBitCap lam C
    let distance := 3^Nat.clog 3 (μ^3)
    let error := 4*(16 : ℝ)^d*nativeFactorizableError (protocolPreparationJobs lam C).length checks distance (μ^3 : ℕ)
    ∀ (hRecorded : ∀ (roster : Roster lam C), ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b)
      (front := front) (prior := prior) (V := V) (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C
      (fun s => nativeOutputWord width (some s)) (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster)
      reference q True true true)
    (ready : ∀ tape : Str,
      let x := commonInput lam C
      let pub := pubFamily lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup pub b lam C (suffix x).length plans
      Nonempty (RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) ∧
        p.evalCode = sourceCircuit.code ∧
        SourcePacketsFit S p.security p.depth pub.packetSize pub.data pub.gates pub.reports ∧
        pub.reports ≤ V.msgBound x ∧ 9 ≤ V.msgBound x)
    (hLowTail : ProtocolNativeOriginalGraphLowTailSpec (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (family := pubFamily) hLayout lam C),
    ProtocolNativePristineRankedAttainedProfileCellWitnesses (S := S) (b := b) front prior V suffix offset pubFamily
      lam C P reference width T f majority q word target error := by sorry
