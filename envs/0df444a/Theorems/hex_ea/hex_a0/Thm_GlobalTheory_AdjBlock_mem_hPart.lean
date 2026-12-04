-- Prove2me | Theorems.hex_ea.hex_a0.Thm_GlobalTheory_AdjBlock_mem_hPart
-- name    : GlobalTheory.AdjBlock.mem_hPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:48.424526+00:00
-- url     : https://prove2.me/theorems/eaa056b5-dae7-5cec-aa51-04a71bba99a0
-- title:
--   Adj Block: mem h Part
-- statement:
--   The Adj Block construction uses the mem h Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsEquivariant.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsEquivariant.lean#L38-L51

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.AdjBlock.mem_hPart {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {J : Subgroup (GA D V)} {H : HMod (MMap M)}
    {Pl0 : Type} {ok : Set Pl0} {pl : Pl0 → Pl D.host.E} {q : Pl0 → ℕ} (hq : ∀ P : ok, 0 < q P)
    {T : ok × ℕ → Module.End ℂ H.H}
    (hT : ∀ (P : ok) (k : ℕ), k ≤ V.rank → ∀ α : GA D V, IsHeckeAt V (pl P) k α → ∀ B : Finset (GA D V),
      Bridge.IsDC J α⁻¹ B → ∀ x, H.e (T (P, k) x) = heckeOn M B (H.e x))
    {c : ok × ℕ → ℂ} {e : H.H} (he : ∀ i, T i e = c i • e) :
    H.e e ∈ hPart M J ok pl q (polOf ok V.rank q c) := by sorry
