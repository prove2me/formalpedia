-- Prove2me | Theorems.hex_f9.hex_1f.Thm_BookProof_QgCouplingDGammaSum_coupling_quadForm_le
-- name    : BookProof.QgCouplingDGammaSum.coupling_quadForm_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:18:00.446975+00:00
-- url     : https://prove2.me/theorems/f91fcd61-507d-4a74-bf13-f07379d6ef44
-- title:
--   `BookProof.QgCouplingDGammaSum.coupling_quadForm_le` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (hpos : ∀ i ∈ s, IsPosCol (cols i)) {i : ι} (hi : i ∈ s) (x : lpFiniteModes...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.coupling_quadForm_le` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (hpos : ∀ i ∈ s, IsPosCol (cols i)) {i : ι} (hi : i ∈ s) (x : lpFiniteModes Conf) : quadForm (dGammaOp (cols i)) x ≤ quadForm (dGammaOp (fun k => ∑ j ∈ s, cols j k)) x
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.coupling_quadForm_le`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.coupling_quadForm_le
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.coupling_quadForm_le {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)}
    (hpos : ∀ i ∈ s, IsPosCol (cols i)) {i : ι} (hi : i ∈ s) (x : lpFiniteModes Conf) :
    quadForm (dGammaOp (cols i)) x
      ≤ quadForm (dGammaOp (fun k => ∑ j ∈ s, cols j k)) x := by sorry
