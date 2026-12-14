-- Prove2me | Theorems.hex_f5.hex_b4.Thm_HousingImprove_hmMain_init_spec
-- name    : HousingImprove.hmMain_init_spec
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-14T18:31:03.238021+00:00
-- url     : https://prove2.me/theorems/f5b4f32f-2e3e-550f-8d19-f4bac8006cbc
-- title:
--   Specification and linear-time bound of the initialization loops of `hmMain`
-- statement:
--   Running the two initialization loops of `hmMain` on a housing market $H$ (presented by $I$), a $p$-improvement $H'$ (presented by $I'$), and a core allocation $X$ of $H$ takes at most $8n + 60|I|$ unit operations, establishes all data-structure invariants matching the abstract initial state `hmInit X (Qset H' X p)`, and bounds the initial iteration measure by $3M + 13n$ and the initial amortized potential by $680|I|$.
-- source:
--   Schlotter, Biró, Fleiner, The core of housing markets from an agent's perspective: Is it worth sprucing up your home?, arXiv:2110.06875v3, §4.1 and Lemma 4, pp.12, 18

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg

namespace HousingImprove

theorem hmMain_init_spec :
    ∀ (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)) (fuel c0 : ℕ),
      Represents I H → Represents I' H' → H.IsCore X → IsPImprovement p H H' →
      let F := ((preprocess I).run 0).1
      F.M < fuel →
      let pos0 := Array.replicate n 0
      let mem0 := Array.replicate n 0
      let mark0 := Array.replicate n 0
      let vis0 := Array.replicate F.M false
      let S0 : HMSt :=
        { inQ := Array.replicate n false, Y := Array.replicate (2 * n) none,
          Yin := Array.replicate (2 * n) none, R := Array.replicate (2 * n) false,
          inReg := Array.replicate F.M false, cnt := Array.replicate F.M 0,
          rootN := Array.replicate n none, vroot := Array.replicate n #[],
          inL := Array.replicate n #[], inP := Array.replicate n 0,
          active := #[], blocked := #[] }
      let prog : Prog HMSt := do
        let (_, _, _, _, S) ← forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
          fun (pos, mem, mark, vis, S) a => hmInitAgent I I' X p F fuel pos mem mark vis S a
        forL (List.finRange n) S fun S a => do
          let q ← rd S.inQ a.val false
          let xa ← opn 1 (X a).val
          if q then
            let Y ← wr S.Y a.val (some (n + a.val))
            let Yin ← wr S.Yin (n + a.val) (some a.val)
            let active ← push S.active xa
            let inL ← pushAt S.inL p.val (F.M + a.val)
            pure { S with Y := Y, Yin := Yin, active := active, inL := inL }
          else
            let Y ← wr S.Y a.val (some xa)
            let Yin ← wr S.Yin xa (some a.val)
            let R ← wr S.R (n + a.val) true
            pure { S with Y := Y, Yin := Yin, R := R }
      let res := prog.run c0
      let S := res.1
      let s0 := hmInit X (Qset H' X p)
      let enc : Tilde (Qset H' X p) → ℕ := Sum.elim Fin.val (fun q => n + q.1.val)
      let alive := (Finset.univ.filter (fun v : Fin F.M => S.inReg.getD v.val false = true)).card
      let unDum := (Finset.univ.filter (fun q : Fin n =>
        S.R.getD (n + q.val) true = false ∧ S.Y.getD (n + q.val) none = none)).card
      let notIrr := (Finset.univ.filter (fun u : Fin (2 * n) => S.R.getD u.val true = false)).card
      let remL := ∑ u : Fin n, ((S.inL.getD u.val #[]).size - S.inP.getD u.val 0)
      let unR := ∑ a ∈ Finset.univ.filter (fun a : Fin n => (S.rootN.getD a.val none).isNone),
        (S.vroot.getD a.val #[]).size
      let unS := ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
        S.inReg.getD v.val false = true ∨ S.rootN.getD (F.own.getD v.val 0) none = some v.val),
        (F.upF.getD v.val #[]).size
      let m0 := 3 * alive + 3 * unDum + 4 * notIrr + 2 * S.active.size + S.blocked.size
      let phi0 := 40 * m0 + 7 * remL + 5 * unR + 5 * unS + 4 * alive
      res.2 ≤ c0 + 8 * n + 60 * I.size ∧
      S.inQ.size = n ∧ S.Y.size = 2 * n ∧ S.Yin.size = 2 * n ∧ S.R.size = 2 * n ∧
      S.inReg.size = F.M ∧ S.cnt.size = F.M ∧ S.rootN.size = n ∧
      S.vroot.size = n ∧ S.inL.size = n ∧ S.inP.size = n ∧
      (∀ a : Fin n, S.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
      (∀ a : Fin n, S.R.getD a.val true = true ↔ Sum.inl a ∈ s0.R) ∧
      (∀ a : Fin n, S.R.getD (n + a.val) true = true ↔
        ∀ h : a ∈ Qset H' X p, Sum.inr ⟨a, h⟩ ∈ s0.R) ∧
      (∀ x : Tilde (Qset H' X p), S.Y.getD (enc x) none = (s0.Y x).map enc) ∧
      (∀ a : Fin n, a ∉ Qset H' X p → S.Y.getD (n + a.val) none = none) ∧
      (∀ y : Tilde (Qset H' X p),
        (∀ x, S.Yin.getD (enc y) none = some (enc x) ↔ s0.Y x = some y) ∧
        (S.Yin.getD (enc y) none = none ↔ ∀ x, s0.Y x ≠ some y)) ∧
      (∀ a : Fin n, Sum.inl a ∉ s0.R →
        ∃ y, s0.Y (.inl a) = some y ∧
        ((S.rootN.getD a.val none = none ∧ tildeIota p y = p ∧
          (S.vroot.getD a.val #[]).toList.Nodup ∧
          (∀ v ∈ (S.vroot.getD a.val #[]).toList,
            v < F.M ∧ F.own.getD v 0 = a.val ∧ S.inReg.getD v false = true)) ∨
         (∃ r < F.M, S.rootN.getD a.val none = some r ∧
          F.own.getD r 0 = a.val ∧ F.gid.getD r 0 = (tildeIota p y).val ∧
          S.inReg.getD r false = false ∧ (a ≠ p → tildeIota p y ≠ p)))) ∧
      (∀ a : Fin n, Sum.inl a ∉ s0.R →
        ∀ y, s0.Y (.inl a) = some y →
        ∀ v < F.M, F.own.getD v 0 = a.val →
          ∀ b : Fin n, F.gid.getD v 0 = b.val →
            (S.inReg.getD v false = true ↔ H'.lt a (tildeIota p y) b)) ∧
      (∀ a : Fin n, Sum.inl a ∉ s0.R →
        ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
          let outs0 := match S.rootN.getD a.val none with
            | none => S.vroot.getD a.val #[]
            | some r => F.upF.getD r #[]
          S.cnt.getD v 0 =
            (if v ∈ outs0.toList then 1 else 0) +
            ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length ∧
          0 < S.cnt.getD v 0) ∧
      (∀ u : Fin n, ∀ e ∈ (S.inL.getD u.val #[]).toList,
        (e < F.M ∧ F.gid.getD e 0 = u.val) ∨
        (∃ q : Fin n, q ∈ Qset H' X p ∧ e = F.M + q.val ∧ u = p)) ∧
      (∀ u : Fin n, (S.inL.getD u.val #[]).toList.Nodup) ∧
      (∀ u : Fin n, S.inP.getD u.val 0 ≤ (S.inL.getD u.val #[]).size) ∧
      (∀ u : Fin n, ∀ v < F.M, F.gid.getD v 0 = u.val → S.inReg.getD v false = true →
        (∃ a : Fin n, F.own.getD v 0 = a.val ∧ Sum.inl a ∉ s0.R) →
        ∃ i < (S.inL.getD u.val #[]).size,
          S.inP.getD u.val 0 ≤ i ∧ (S.inL.getD u.val #[]).getD i 0 = v) ∧
      (∀ q : Fin n, (hq : q ∈ Qset H' X p) →
        Sum.inr ⟨q, hq⟩ ∉ s0.R → s0.Y (.inr ⟨q, hq⟩) = none →
        ∃ i < (S.inL.getD p.val #[]).size,
          S.inP.getD p.val 0 ≤ i ∧ (S.inL.getD p.val #[]).getD i 0 = F.M + q.val) ∧
      (∀ x ∈ S.active.toList, x < 2 * n) ∧
      (∀ x ∈ S.blocked.toList, x < 2 * n) ∧
      (∀ x : Tilde (Qset H' X p), x ∈ s0.U → x ∉ s0.V →
        enc x ∈ S.active.toList ∨ enc x ∈ S.blocked.toList) ∧
      (∀ x : Tilde (Qset H' X p), enc x ∈ S.blocked.toList →
        ∀ a, ¬ s0.Aug H' p a x) ∧
      m0 ≤ 3 * F.M + 13 * n ∧
      phi0 ≤ 680 * I.size := by
  sorry

end HousingImprove
