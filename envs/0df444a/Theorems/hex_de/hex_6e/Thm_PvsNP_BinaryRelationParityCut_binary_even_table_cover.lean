-- Prove2me | Theorems.hex_de.hex_6e.Thm_PvsNP_BinaryRelationParityCut_binary_even_table_cover
-- name    : PvsNP.BinaryRelationParityCut.binary_even_table_cover
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T06:14:10.761086+00:00
-- url     : https://prove2.me/theorems/de6ed150-79db-5beb-9417-5d0f28685335
-- title:
--   Binary tape relations require at least two to the number of columns parts to cover even triples
-- statement:
--   A Boolean table has $n$ columns of three bits each. A table is valid when each column has even parity. Each member of a finite family admits precisely the tables satisfying all of its binary tests. A test can inspect any two bit positions, including positions from different columns. Suppose every admitted table is valid and every valid table is admitted by at least one family member. Then the family has size at least $2^n$.
-- source:
--   Binary relations and separated parity blocks. For the general width framework see the Satisfiability Coding Lemma, https://cseweb.ucsd.edu/~paturi/myPapers/pubs/PaturiPudlakZane_1999_cjtcs.pdf .

import Mathlib

set_option autoImplicit false

theorem PvsNP.BinaryRelationParityCut.binary_even_table_cover (n : ℕ) {Index Query : Type*} [Fintype Index]
    (addresses : Index → Query → (Fin n × Fin 3) × (Fin n × Fin 3))
    (test : Index → Query → Bool × Bool → Prop)
    (accepted : Index → Finset (Fin n → Bool × Bool × Bool))
    (describes : let bit := fun (table : Fin n → Bool × Bool × Bool) (address : Fin n × Fin 3) =>
        let row := table address.1
        (![row.1, row.2.1, row.2.2] : Fin 3 → Bool) address.2
      ∀ i table, table ∈ accepted i ↔ ∀ q,
        test i q (bit table (addresses i q).1, bit table (addresses i q).2))
    (sound : ∀ i table, table ∈ accepted i → ∀ j,
      ((table j).1 ^^ (table j).2.1) = (table j).2.2)
    (cover : ∀ table : Fin n → Bool × Bool × Bool,
      (∀ j, ((table j).1 ^^ (table j).2.1) = (table j).2.2) → ∃ i, table ∈ accepted i) :
    2^n ≤ Fintype.card Index := by sorry
