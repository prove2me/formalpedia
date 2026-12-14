-- Prove2me | Theorems.hex_ff.hex_34.Thm_HousingImprove_hmAdvance_spec
-- name    : HousingImprove.hmAdvance_spec
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-14T18:22:29.021219+00:00
-- url     : https://prove2.me/theorems/ff344318-e4e4-5809-8592-491d3c59f19a
-- title:
--   Specification and amortized linear-time bound of `hmAdvance`
-- statement:
--   When an alive real agent $a \in N \setminus R$ in a reachable HM-Improve state $s$ advances its allocation to the house of a node $e$ in its current envy region, `hmAdvance F fuel S a e` updates `rootN[a]` to `some e`, shrinks $a$'s active region `inReg` to the strict upper set of `gid[e]` in $H'_a$, maintains exact positive in-degrees `cnt` for the surviving region nodes, preserves all other agents' entries and all other fields of `HMSt`, strictly decreases the number of active region nodes, and satisfies the amortized cost bound $c' + 5\,\mathrm{unR}(S') + 5\,\mathrm{unS}(S') + 4\,\mathrm{alive}(S') \le c_0 + 6 + 5\,\mathrm{unR}(S) + 5\,\mathrm{unS}(S) + 4\,\mathrm{alive}(S)$.
-- source:
--   Schlotter, Biró, Fleiner, The core of housing markets from an agent's perspective: Is it worth sprucing up your home?, arXiv:2110.06875v3, Lemma 4, p.18

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg

namespace HousingImprove

theorem hmAdvance_spec :
    ∀ (n : ℕ) (H H' : Market (Fin n)) (I : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)) (fuel : ℕ)
      (s : HMState (Qset H' X p)) (S : HMSt)
      (a : Fin n) (y_old : Tilde (Qset H' X p)) (e c0 : ℕ),
      Represents I H → H.IsCore X → IsPImprovement p H H' →
      HMReachable H' X p (Qset H' X p) s →
      let F := ((preprocess I).run 0).1
      F.M < fuel →
      S.cnt.size = F.M → S.inReg.size = F.M → S.rootN.size = n →
      Sum.inl a ∉ s.R → s.Y (.inl a) = some y_old →
      ((S.rootN.getD a.val none = none ∧ tildeIota p y_old = p ∧
        (S.vroot.getD a.val #[]).toList.Nodup ∧
        (∀ v ∈ (S.vroot.getD a.val #[]).toList,
          v < F.M ∧ F.own.getD v 0 = a.val ∧ S.inReg.getD v false = true)) ∨
       (∃ r < F.M, S.rootN.getD a.val none = some r ∧
        F.own.getD r 0 = a.val ∧ F.gid.getD r 0 = (tildeIota p y_old).val ∧
        S.inReg.getD r false = false ∧ (a ≠ p → tildeIota p y_old ≠ p))) →
      (∀ v < F.M, F.own.getD v 0 = a.val →
        ∀ b : Fin n, F.gid.getD v 0 = b.val →
          (S.inReg.getD v false = true ↔ H'.lt a (tildeIota p y_old) b)) →
      (∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
        let outs0 := match S.rootN.getD a.val none with
          | none => S.vroot.getD a.val #[]
          | some r => F.upF.getD r #[]
        S.cnt.getD v 0 =
          (if v ∈ outs0.toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length ∧
        0 < S.cnt.getD v 0) →
      e < F.M → F.own.getD e 0 = a.val → S.inReg.getD e false = true →
      let res := (hmAdvance F fuel S a.val e).run c0
      let S' := res.1
      let alive (T : HMSt) : ℕ :=
        (Finset.univ.filter (fun v : Fin F.M => T.inReg.getD v.val false = true)).card
      let unR (T : HMSt) : ℕ :=
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => (T.rootN.getD b.val none).isNone),
          (T.vroot.getD b.val #[]).size
      let unS (T : HMSt) : ℕ :=
        ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
            T.inReg.getD v.val false = true ∨
            T.rootN.getD (F.own.getD v.val 0) none = some v.val),
          (F.upF.getD v.val #[]).size
      S'.inQ = S.inQ ∧ S'.Y = S.Y ∧ S'.Yin = S.Yin ∧ S'.R = S.R ∧
      S'.vroot = S.vroot ∧ S'.inL = S.inL ∧ S'.inP = S.inP ∧
      S'.active = S.active ∧ S'.blocked = S.blocked ∧
      S'.cnt.size = F.M ∧ S'.inReg.size = F.M ∧ S'.rootN.size = n ∧
      (∀ b < n, b ≠ a.val → S'.rootN.getD b none = S.rootN.getD b none) ∧
      S'.rootN.getD a.val none = some e ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val →
        S'.inReg.getD v false = S.inReg.getD v false ∧ S'.cnt.getD v 0 = S.cnt.getD v 0) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val →
        ∀ be b : Fin n, F.gid.getD e 0 = be.val → F.gid.getD v 0 = b.val →
          (S'.inReg.getD v false = true ↔ H'.lt a be b)) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val → S'.inReg.getD v false = true →
        S'.cnt.getD v 0 =
          (if v ∈ (F.upF.getD e #[]).toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => S'.inReg.getD u false)).length ∧
        0 < S'.cnt.getD v 0) ∧
      (∀ v < F.M, S'.inReg.getD v false = true → S.inReg.getD v false = true) ∧
      S'.inReg.getD e false = false ∧
      alive S' < alive S ∧
      res.2 + 5 * unR S' + 5 * unS S' + 4 * alive S' ≤
        c0 + 6 + 5 * unR S + 5 * unS S + 4 * alive S := by
  sorry

end HousingImprove
