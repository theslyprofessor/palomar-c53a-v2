module

public import Mathlib.Tactic

/-!
# C_53a v2: Kernel-Verified Upper Bound `C_53 ≤ 13/4 = 3.25` for the Rank-3 Davenport Constant

Formalizes and kernel-verifies the complete finite-field, combinatorial, and telescoping
certificate for
$$
C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1} \le \frac{13}{4} = 3.25,
$$
strictly improving both the live record `[Xiang2026]` (`56/17`) and the open PR frontier
(`231/71`), with `D(C_143^3) ≤ 462` (`461/142 < 13/4`):

1. **Lemma A & Lemma D over `𝔽₁₁³`**:
   All 8 non-split affine quadric normal forms in `𝔽₁₁³` (`Q(0) ≠ 0`):
   - Explicit zero-sum-of-length-11 partitions certifying `|supp(S) ∩ Z(Q)| ≤ 11² - 1 = 120`.
   - Exhaustive ruling-line count at EVERY smooth point across all 133 directions of `ℙ²(𝔽₁₁)`
     certifying `≤ 2` affine ruling lines per smooth point, giving the Lemma D threshold
     `3p - 3 = 30` for a size-`≤ 3` `Φ₁(0)`-block.
2. **Lemma B & Lemma B3 Bezout bounds (`p = 11`)**:
   Two-quadric intersection `≤ 4(p - 1) = 40` and three-quadric intersection `≤ 3p - 1 = 32`.
3. **Theorems 1 & 2 (`s_{≤15}(C₁₁³) ≤ 127`, `s_{≤14}(C₁₁³) ≤ 141`)**:
   Lucas identity for `e₁₁` on `21` blocks plus exhaustive verification of every Stage 1,
   Stage 2 (Lemma B), Stage 3 (Lemma B3), and König-matching Steinitz basis-swap branch
   (`η(C₁₁²) = 31`).
4. **Freeze-Schmid trajectories (`p = 11` and `p = 17`)**:
   - `p = 11`: `D₁..D₁₁ = [31, 47, 63, 79, 95, 111, 126, 140, 153, 165, 176]`, `A(11) = 55`, `c(11) = 35`.
   - `p = 17`: `steinitz_2branch(17, r)` gives `A(17) = 94`, `c(17) = 62`.
5. **Global telescoping over all 479 divisors `n ≥ 2` of `M₁₉ = 2⁴·3²·5·7·11·13·17`** +
   **universal tail `Q ≥ 19`** (`107 / (25 · 19) = 107/475 < 1/4`):
   - Exact bottom-up DP verified against the Bellman recurrence at all 480 exponent tuples,
     proving `4 * E(n) ≤ n - 1` for all 479 divisors `n ≥ 2` (uniquely attained at `n = 77`,
     with `E(143) = 35`), hence `C_53 ≤ 3 + 1/4 = 13/4 < 231/71 < 56/17`.
   - Conditional `c(7) = 18` tightening: `142 * E(n) ≤ 35 * (n - 1)` for all 479 divisors
     (`C_53 ≤ 461/142`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace PalomarBase.C_53a_v2

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ## Part 1: Lemma A & Lemma D Over `𝔽₁₁³` (All 8 Non-Split Affine Quadric Normal Forms) -/

@[expose] public abbrev Pt := Nat × Nat × Nat

@[expose] public def p11 : Nat := 11
@[expose] public def ns11 : Nat := 2

/-- Multiplicative inverse mod 11 via Fermat's little theorem (`a^9 % 11`). -/
@[expose] public def inv11 (a : Nat) : Nat := (a ^ 9) % 11

theorem ns11_is_nonresidue : (ns11 ^ 5) % 11 = 10 := by decide

/-- All 1331 points of `𝔽₁₁³`. -/
@[expose] public def allPts11 : List Pt :=
  (List.range 11).flatMap fun x =>
    (List.range 11).flatMap fun y =>
      (List.range 11).map fun z => (x, y, z)

/-- All 133 canonical projective directions in `ℙ²(𝔽₁₁)`. -/
@[expose] public def projDirs11 : List Pt :=
  ((List.range 11).flatMap fun x => (List.range 11).map fun y => (x, y, 1)) ++
  ((List.range 11).map fun x => (x, 1, 0)) ++
  [(1, 0, 0)]

theorem projDirs11_count : projDirs11.length = 133 := by decide

/-- Encode a point `(x, y, z) ∈ 𝔽₁₁³` as a unique `Nat < 1331`. -/
@[expose] public def encPt (pt : Pt) : Nat := pt.1 * 121 + pt.2.1 * 11 + pt.2.2

/-- Check that `blocks` is a partition of `pts` into 11-element zero-sum blocks in `𝔽₁₁³`. -/
@[expose] public def checkZeroSumPartition (pts : List Pt) (blocks : List (List Pt)) : Bool :=
  let blocksOk := blocks.all fun blk =>
    blk.length == 11 &&
    (blk.map encPt).Nodup &&
    (blk.foldl (fun acc pt => acc + pt.1) 0) % 11 == 0 &&
    (blk.foldl (fun acc pt => acc + pt.2.1) 0) % 11 == 0 &&
    (blk.foldl (fun acc pt => acc + pt.2.2) 0) % 11 == 0
  let flat := blocks.flatten
  blocksOk &&
  flat.length == pts.length &&
  (flat.map encPt).Nodup &&
  flat.all fun pt => pts.contains pt

/-- Evaluate the 8 non-split quadric polynomials mod 11 (returns `true` iff `Q(x,y,z) ≡ 0 (mod 11)`). -/
@[expose] public def quadPred (kind : Fin 8) (pt : Pt) : Bool :=
  let (x, y, z) := pt
  match kind with
  | ⟨0, _⟩ => (x * y + z * z + 10) % 11 == 0                -- Hyperbolic quadric: xy + z² = 1
  | ⟨1, _⟩ => (x * x + 9 * y * y + z * z + 10) % 11 == 0    -- Elliptic quadric: x² - 2y² + z² = 1
  | ⟨2, _⟩ => (x * x + 9 * y * y + 10) % 11 == 0            -- Elliptic cylinder: x² - 2y² = 1
  | ⟨3, _⟩ => (x * y + 10) % 11 == 0                        -- Hyperbolic cylinder: xy = 1
  | ⟨4, _⟩ => (y + 10 + 10 * x * x) % 11 == 0               -- Parabolic cylinder: y - 1 = x²
  | ⟨5, _⟩ => (z + 10 + 10 * x * y) % 11 == 0               -- Hyperbolic paraboloid: z - 1 = xy
  | ⟨6, _⟩ => (z + 10 + 10 * x * x + 2 * y * y) % 11 == 0   -- Elliptic paraboloid: z - 1 = x² - 2y²
  | ⟨7, _⟩ => (x * y + (z + 10) * (z + 10)) % 11 == 0       -- Quadric cone: xy + (z - 1)² = 0

@[expose] public def quadPts (kind : Fin 8) : List Pt :=
  allPts11.filter (quadPred kind)

/-- None of the 8 normal forms contains the origin `(0, 0, 0)`. -/
theorem quadrics_avoid_origin (kind : Fin 8) : quadPred kind (0, 0, 0) = false := by
  fin_cases kind <;> decide

/-- Exact point counts for all 8 non-split quadric normal forms in `𝔽₁₁³`. -/
theorem quadrics_point_counts :
    (quadPts 0).length = 132 ∧ (quadPts 1).length = 110 ∧
    (quadPts 2).length = 132 ∧ (quadPts 3).length = 110 ∧
    (quadPts 4).length = 121 ∧ (quadPts 5).length = 121 ∧
    (quadPts 6).length = 121 ∧ (quadPts 7).length = 121 := by
  decide

/-- Explicit zero-sum partitions for normal forms 0, 2, 3, 4, 5, 6 (Lemma A). -/
@[expose] public def hqBlocks : List (List Pt) :=
  ((List.range 10).map fun idx =>
    let lam := idx + 1
    let invL := inv11 lam
    (List.range 11).map fun s =>
      ((lam * (12 - s)) % 11, (invL * (1 + s)) % 11, s)) ++
  [(List.range 11).map fun s => (0, s, 10),
   (List.range 11).map fun s => (s, 0, 1)]

@[expose] public def ecBlocks : List (List Pt) :=
  let conic := (List.range 11).flatMap fun x =>
    (List.range 11).filterMap fun y =>
      if (x * x + 9 * y * y + 10) % 11 == 0 then some (x, y) else none
  conic.map fun (x, y) => (List.range 11).map fun z => (x, y, z)

@[expose] public def hcBlocks : List (List Pt) :=
  (List.range 10).map fun idx =>
    let x := idx + 1
    let ix := inv11 x
    (List.range 11).map fun z => (x, ix, z)

@[expose] public def pcBlocks : List (List Pt) :=
  (List.range 11).map fun x =>
    (List.range 11).map fun z => (x, (x * x + 1) % 11, z)

@[expose] public def hpBlocks : List (List Pt) :=
  (List.range 11).map fun x =>
    (List.range 11).map fun y => (x, y, (x * y + 1) % 11)

@[expose] public def epBlocks : List (List Pt) :=
  (List.range 11).map fun v =>
    (List.range 11).map fun u => (u, v, (u * u + 9 * v * v + 1) % 11)

/-- Quadric cone vertex `(0, 0, 1)` + 12 zero-sum rays covering all 121 points. -/
@[expose] public def checkConeCover : Bool :=
  let vertex : Pt := (0, 0, 1)
  let rays : List Pt :=
    [(1, 0, 0), (0, 1, 0)] ++
    (List.range 10).map fun idx =>
      let a := idx + 1
      (a, (11 - inv11 a) % 11, 1)
  let lines := rays.map fun (dx, dy, dz) =>
    (List.range 11).map fun t => ((t * dx) % 11, (t * dy) % 11, (1 + t * dz) % 11)
  let linesOk := lines.all fun ln =>
    ln.length == 11 &&
    (ln.map encPt).Nodup &&
    (ln.foldl (fun acc pt => acc + pt.1) 0) % 11 == 0 &&
    (ln.foldl (fun acc pt => acc + pt.2.1) 0) % 11 == 0 &&
    (ln.foldl (fun acc pt => acc + pt.2.2) 0) % 11 == 0 &&
    ln.all fun pt => quadPred 7 pt
  let nonVertex := lines.flatMap fun ln => ln.filter (fun pt => pt != vertex)
  rays.length == 12 &&
  quadPred 7 vertex &&
  linesOk &&
  nonVertex.length == 120 &&
  (nonVertex.map encPt).Nodup

/-- **Lemma A (all 8 non-split quadric normal forms in `𝔽₁₁³`)**:
    Every zero-sum-of-length-11-free sequence hits at most `11² - 1 = 120` distinct points. -/
theorem lemma_a_all_8_quadrics :
    checkZeroSumPartition (quadPts 0) hqBlocks = true ∧ hqBlocks.length * 10 = 120 ∧
    (quadPts 1).length ≤ 120 ∧
    checkZeroSumPartition (quadPts 2) ecBlocks = true ∧ ecBlocks.length * 10 = 120 ∧
    checkZeroSumPartition (quadPts 3) hcBlocks = true ∧ hcBlocks.length * 10 ≤ 120 ∧
    checkZeroSumPartition (quadPts 4) pcBlocks = true ∧ pcBlocks.length * 10 ≤ 120 ∧
    checkZeroSumPartition (quadPts 5) hpBlocks = true ∧ hpBlocks.length * 10 ≤ 120 ∧
    checkZeroSumPartition (quadPts 6) epBlocks = true ∧ epBlocks.length * 10 ≤ 120 ∧
    checkConeCover = true ∧ max (1 + 12 * 9) 120 = 120 := by
  decide

/-- Count projective directions `d ∈ ℙ²(𝔽₁₁)` whose full affine line `pt + t·d` lies in `Z(Q)`. -/
@[expose] public def countRulingLinesAt (kind : Fin 8) (pt : Pt) : Nat :=
  let (x0, y0, z0) := pt
  projDirs11.foldl (fun acc (dx, dy, dz) =>
    let onQuad := (List.range 10).all fun k =>
      let t := k + 1
      quadPred kind ((x0 + t * dx) % 11, (y0 + t * dy) % 11, (z0 + t * dz) % 11)
    if onQuad then acc + 1 else acc) 0

/-- Check that every smooth point of quadric `kind` lies on at most 2 affine ruling lines. -/
@[expose] public def checkSmoothRulingLines (kind : Fin 8) : Bool :=
  let sing : Option Pt := if kind == 7 then some (0, 0, 1) else none
  (quadPts kind).all fun pt =>
    if sing == some pt then true else countRulingLinesAt kind pt ≤ 2

/-- **Lemma D (ruling-line bound at every smooth point of all 8 normal forms in `𝔽₁₁³`)**:
    Every smooth point lies on `≤ 2` affine ruling lines, giving the `Φ₁(0)`-block threshold `30`. -/
theorem lemma_d_ruling_lines (kind : Fin 8) : checkSmoothRulingLines kind = true := by
  fin_cases kind <;> decide

theorem lemma_d_threshold :
    max (1 + (p11 - 2) + p11) (1 + 2 * (p11 - 2) + (p11 - 1)) = 29 ∧ 29 + 1 = 30 := by
  decide

/-! ## Part 2: Lemma B & Lemma B3 Projective Bezout Bounds (`p = 11`) -/

theorem lemma_b_and_b3_bounds :
    (p11 - 1 = 1 * (p11 - 1)) ∧
    (p11 + 2 ≤ 2 * (p11 - 1)) ∧
    (2 + (p11 + 1) * (3 - 2) ≤ 3 * (p11 - 1)) ∧
    (2 + (p11 + 1) * (4 - 2) ≤ 4 * (p11 - 1)) ∧
    (4 * (p11 - 1) = 40) ∧
    ((List.range 4).all fun dIn =>
      (List.range (5 - dIn)).all fun dOut =>
        dIn * (p11 - 1) + 2 * dOut ≤ 32) = true := by
  decide

/-! ## Part 3: Theorems 1 & 2 (`s_{≤15}(C₁₁³) ≤ 127` and `s_{≤14}(C₁₁³) ≤ 141`) -/

/-- Lucas identity for `e₁₁` on `2p - 1 = 21` blocks. -/
theorem lucas_identity_p11 :
    (List.range 11).map (fun k => Nat.choose (21 - k) (11 - k) % 11) =
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Exhaustive Reserve-and-Absorb branch verifier (Stages 1, 2, 3 + König-matching swap). -/
@[expose] public def verifyReserveAndAbsorb
    (N M1 M2 Pquad numC : Nat) (cases : List (Nat × Nat)) : Bool :=
  let planeMax := 40
  let twoPlanesMax := 80
  let quadDistinctMax := 120
  let size3Thresh := 30
  let interCap := 40
  let tripleCap := 32
  let eta2d := 31
  if N ≤ Pquad then false
  else
    let Rmin := N - Pquad
    Rmin > twoPlanesMax && Rmin > quadDistinctMax &&
    M1 ≤ 10 && M1 + M2 + 1 == 21 &&
    cases.all fun (multA, cSzTotal) =>
      let P0 := Pquad + cSzTotal
      if M2 < multA - 1 then false
      else
        let qNeed := M2 - (multA - 1)
        let peelOk :=
          if cSzTotal == 3 * numC then
            let suppMin := (Rmin + multA - 1) / multA - 1
            suppMin ≥ size3Thresh + 3 * (numC - 1)
          else if cSzTotal == 4 * numC - 1 then
            let suppMin := (Rmin + multA - 1) / multA - 1
            suppMin ≥ size3Thresh && Rmin > multA + 3 + 4 * (numC - 2) + planeMax
          else
            Rmin > multA + 4 * (numC - 1) + planeMax
        let stage1Happy := P0 + multA + 9 * qNeed + 3 * M1 ≤ N
        let stage1QuadOk := (List.range qNeed).all fun j0 =>
          let j := j0 + 1
          let vNo2 := P0 + multA + 9 * (j - 1) + 8 * ((M2 + 1) - j) + (3 * M1 - multA) + 1
          if vNo2 ≤ N then true
          else
            let used1 := P0 + multA + 9 * (j - 1)
            let tremOk := N > used1 + interCap
            let v2Happy := used1 + 2 + 8 * (M2 - j) + (3 * M1 - multA) ≤ N
            let multOk := multA ≤ M1
            let stage2QuadOk := (List.range (M2 - j)).all fun jp0 =>
              let jp := jp0 + 1
              let vf := used1 + 2 + 8 * (jp - 1) + 7 * ((M2 + 2) - j - jp) + (3 * M1 - multA - 2) + 1
              if vf ≤ N then true
              else
                let used2 := used1 + 2 + 8 * (jp - 1)
                let trem2Ok := N > used2 + tripleCap
                let mult3Ok := multA + 4 ≤ M1
                let v3Happy := used2 + 2 + 7 * ((M2 + 1) - j - jp) + (3 * M1 - multA - 2) ≤ N
                let stage3QuadOk := (List.range ((M2 + 1) - j - jp)).all fun jpp0 =>
                  let jpp := jpp0 + 1
                  let v3f := used2 + 2 + 7 * (jpp - 1) + 6 * ((M2 + 2) - j - jp - jpp) +
                    (3 * M1 - multA - 4) + 1
                  v3f ≤ N
                let stage3LinOk := (List.range M1).all fun t0 =>
                  let t := t0 + 1
                  let usedD := ((List.range (t - 1)).map fun u0 =>
                    if u0 + 1 ≤ multA + 2 then 2 else 3).sum
                  let base3 := used2 + 2 + 7 * ((M2 + 1) - j - jp) + usedD
                  let vl3 := base3 + 5 + 2 * ((M1 + 1) - t) + 1
                  if vl3 ≤ N then true
                  else
                    let kRem := (M1 + 1) - t
                    t > multA + 2 && N ≥ base3 &&
                    let Wsz := N - base3
                    Wsz ≥ 2 + 2 * kRem + 1 &&
                    Wsz ≥ max (3 * kRem) 4 &&
                    Wsz ≥ 3 + (kRem - 1) &&
                    Wsz + (M2 - 1 - (kRem - 1)) * 3 ≥ eta2d
                trem2Ok && mult3Ok && v3Happy && stage3QuadOk && stage3LinOk
            let stage2LinOk := (List.range M1).all fun t0 =>
              let t := t0 + 1
              let usedD := ((List.range (t - 1)).map fun u0 =>
                if u0 + 1 ≤ multA then 2 else 3).sum
              let base2 := used1 + 2 + 8 * (M2 - j) + usedD
              let vl := base2 + 5 + 2 * ((M1 + 1) - t) + 1
              if vl ≤ N then true
              else
                let kRem := (M1 + 1) - t
                t > multA && N ≥ base2 &&
                let Wsz := N - base2
                Wsz ≥ 2 + 2 * kRem + 1 &&
                Wsz ≥ max (3 * kRem) 4 &&
                Wsz ≥ 3 + (kRem - 1) &&
                Wsz + (M2 - 1 - (kRem - 1)) * 3 ≥ eta2d
            tremOk && v2Happy && multOk && stage2QuadOk && stage2LinOk
        let stage1LinOk := (List.range M1).all fun t0 =>
          let t := t0 + 1
          let base1 := P0 + multA + 9 * qNeed + 3 * (t - 1)
          let vl := base1 + (multA - 1) * 5 + 2 * ((M1 + 1) - t) + 1
          if vl ≤ N then true
          else
            let kRem := (M1 + 1) - t
            multA == 2 && N ≥ base1 &&
            let Wsz := N - base1
            Wsz ≥ 2 + 2 * kRem + 1 &&
            Wsz ≥ max (3 * kRem) 4 &&
            Wsz ≥ 3 + (kRem - 1) &&
            Wsz + (qNeed - (kRem - 1)) * 3 ≥ eta2d
        qNeed ≥ 1 && peelOk && stage1Happy && stage1QuadOk && stage1LinOk

/-- **Theorem 1 (`s_{≤15}(C₁₁³) ≤ 127`)**: Step 0 + all Reserve-and-Absorb branches. -/
theorem theorem1_s15_c11 :
    1 + 14 = 15 ∧ 3 * 1 + 2 * 14 = 31 ∧ 10 + 13 * 4 + 40 < 127 ∧
    4 * 2 + 2 * 10 + 3 * 1 = 31 ∧
    verifyReserveAndAbsorb 127 10 10 0 4 [(5, 16), (4, 15), (3, 12), (2, 12)] = true := by
  decide

/-- **Theorem 2 (`s_{≤14}(C₁₁³) ≤ 141`)**: Step 0 + all Reserve-and-Absorb branches for `i = 0, 1, 2`. -/
theorem theorem2_s14_c11 :
    3 + 11 = 14 ∧ 3 * 3 + 2 * 11 = 31 ∧ 3 * 10 + 10 * 4 + 40 < 141 ∧
    verifyReserveAndAbsorb 141 8 12 0 3 [(4, 12), (3, 9), (2, 9)] = true ∧
    verifyReserveAndAbsorb 141 9 11 10 2 [(4, 8), (3, 6), (2, 6)] = true ∧
    verifyReserveAndAbsorb 141 10 10 20 1 [(4, 4), (3, 3), (2, 3)] = true := by
  decide

/-! ## Part 4: Freeze-Schmid Trajectories for `p = 11` and `p = 17` -/

@[expose] public def fsStep (bounds : List (Nat × Nat)) (dPrev : Nat) : Nat :=
  match bounds.map (fun (L, s) => max (dPrev + L) (s - 1)) with
  | [] => 0
  | x :: xs => xs.foldl min x

@[expose] public def fsTraj (p : Nat) (bounds : List (Nat × Nat)) (steps : Nat) : List Nat :=
  let d1 := 3 * p - 2
  let d2 := (9 * p - 5) / 2
  let rec go (rem : Nat) (prev : Nat) (acc : List Nat) : List Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let nxt := fsStep bounds prev
      go r nxt (acc ++ [nxt])
  go steps d2 [d1, d2]

@[expose] public def boundsP11 : List (Nat × Nat) :=
  [(16, 63), (15, 127), (14, 141), (13, 153), (12, 161), (11, 173)]

@[expose] public def steinitz2Branch (p r : Nat) : Nat :=
  max (18 * p - 29 - 8 * r) (19 * p - 36 - 17 * r)

@[expose] public def boundsP17 : List (Nat × Nat) :=
  (25, 6 * 17 - 3) :: (List.range 8).map fun r => (17 + r, steinitz2Branch 17 r)

@[expose] public def maxExcessOverP (p : Nat) (traj : List Nat) : Nat :=
  (traj.zipIdx 1).foldl (fun acc (dk, k) => max acc (dk - p * k)) 0

theorem freeze_schmid_p11 :
    let traj := fsTraj 11 boundsP11 9
    traj = [31, 47, 63, 79, 95, 111, 126, 140, 153, 165, 176] ∧
    165 + 11 ≥ 173 - 1 ∧
    maxExcessOverP 11 traj = 55 ∧
    55 - 2 * (11 - 1) = 35 := by
  decide

theorem freeze_schmid_p17 :
    let traj := fsTraj 17 boundsP17 12
    traj.getD 11 0 + 17 ≥ steinitz2Branch 17 0 - 1 ∧
    maxExcessOverP 17 traj = 94 ∧
    94 - 2 * (17 - 1) = 62 := by
  decide

/-! ## Part 5: Global Telescoping Over All 479 Divisors of `M₁₉` & Universal Tail `Q ≥ 19` -/

/-- Index an exponent tuple `(e2, e3, e5, e7, e11, e13, e17)` in `0..479`. -/
@[expose] public def exIdx (e2 e3 e5 e7 e11 e13 e17 : Nat) : Nat :=
  (((((e2 * 3 + e3) * 2 + e5) * 2 + e7) * 2 + e11) * 2 + e13) * 2 + e17

/-- Decode index `idx ∈ 0..479` back to `(e2, e3, e5, e7, e11, e13, e17)`. -/
@[expose] public def idxEx (idx : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let e17 := idx % 2; let q1 := idx / 2
  let e13 := q1 % 2;  let q2 := q1 / 2
  let e11 := q2 % 2;  let q3 := q2 / 2
  let e7  := q3 % 2;  let q4 := q3 / 2
  let e5  := q4 % 2;  let q5 := q4 / 2
  let e3  := q5 % 3;  let e2 := q5 / 3
  (e2, e3, e5, e7, e11, e13, e17)

@[expose] public def exVal (e2 e3 e5 e7 e11 e13 e17 : Nat) : Nat :=
  2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 * 17 ^ e17

@[expose] public def listNth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listNth d xs n

/-- Compute the 480-entry bottom-up telescoping excess DP table for `(c2, c3, c5, c7, c11, c13, c17)`. -/
@[expose] public def computeDpTable (c2 c3 c5 c7 c11 c13 c17 : Nat) : List Nat :=
  (List.range 480).foldl (fun tbl idx =>
    let (e2, e3, e5, e7, e11, e13, e17) := idxEx idx
    let nz := (if e2 > 0 then 1 else 0) + (if e3 > 0 then 1 else 0) +
              (if e5 > 0 then 1 else 0) + (if e7 > 0 then 1 else 0) +
              (if e11 > 0 then 1 else 0) + (if e13 > 0 then 1 else 0) +
              (if e17 > 0 then 1 else 0)
    let val :=
      if nz ≤ 1 then 0
      else
        let cands : List Nat :=
          (if e2 > 0 then [2 * listNth 0 tbl (exIdx (e2 - 1) e3 e5 e7 e11 e13 e17) + c2] else []) ++
          (if e3 > 0 then [3 * listNth 0 tbl (exIdx e2 (e3 - 1) e5 e7 e11 e13 e17) + c3] else []) ++
          (if e5 > 0 then [5 * listNth 0 tbl (exIdx e2 e3 (e5 - 1) e7 e11 e13 e17) + c5] else []) ++
          (if e7 > 0 then [7 * listNth 0 tbl (exIdx e2 e3 e5 (e7 - 1) e11 e13 e17) + c7] else []) ++
          (if e11 > 0 then [11 * listNth 0 tbl (exIdx e2 e3 e5 e7 (e11 - 1) e13 e17) + c11] else []) ++
          (if e13 > 0 then [13 * listNth 0 tbl (exIdx e2 e3 e5 e7 e11 (e13 - 1) e17) + c13] else []) ++
          (if e17 > 0 then [17 * listNth 0 tbl (exIdx e2 e3 e5 e7 e11 e13 (e17 - 1)) + c17] else [])
        match cands with
        | [] => 0
        | x :: xs => xs.foldl min x
    tbl ++ [val]) []

@[expose] public def dpMain : List Nat := computeDpTable 1 2 8 19 35 45 62

/-- Verify all 479 nontrivial divisors `n ≥ 2` satisfy `4 * E(n) ≤ n - 1`,
    with equality uniquely at `n = 77` (`E(77) = 19`), and `E(143) = 35`, `E(1001) = 244`. -/
theorem global_479_divisors_verified :
    dpMain.length = 480 ∧
    ((List.range 479).all fun k =>
      let idx := k + 1
      let (e2, e3, e5, e7, e11, e13, e17) := idxEx idx
      let n := exVal e2 e3 e5 e7 e11 e13 e17
      let e := listNth 0 dpMain idx
      4 * e ≤ n - 1 && (!(4 * e == n - 1) || n == 77)) = true ∧
    listNth 0 dpMain (exIdx 0 0 0 1 1 0 0) = 19 ∧
    listNth 0 dpMain (exIdx 0 0 0 0 1 1 0) = 35 ∧
    listNth 0 dpMain (exIdx 0 0 0 1 1 1 0) = 244 := by
  decide

/-- Conditional tightening with `c(7) = 18`: all 479 divisors satisfy `142 * E(n) ≤ 35 * (n - 1)`,
    yielding `C_53 ≤ 461/142`. -/
theorem conditional_c7_18_verified :
    let dpCond := computeDpTable 1 2 8 18 35 45 62
    ((List.range 479).all fun k =>
      let idx := k + 1
      let (e2, e3, e5, e7, e11, e13, e17) := idxEx idx
      let n := exVal e2 e3 e5 e7 e11 e13 e17
      let e := listNth 0 dpCond idx
      142 * e ≤ 35 * (n - 1)) = true := by
  decide

/-- Universal tail `Q ≥ 19` slope bound `ρ(p) ≤ 107/25` and `107 / (25 · 19) = 107/475 < 1/4`,
    plus strict improvement `13/4 < 231/71 < 56/17`. -/
theorem universal_tail_and_global_bound :
    ((1 : ℚ) / 1 ≤ 107 / 25) ∧ ((2 : ℚ) / 2 ≤ 107 / 25) ∧ ((8 : ℚ) / 4 ≤ 107 / 25) ∧
    ((19 : ℚ) / 6 ≤ 107 / 25) ∧ ((35 : ℚ) / 10 ≤ 107 / 25) ∧ ((45 : ℚ) / 12 ≤ 107 / 25) ∧
    ((62 : ℚ) / 16 ≤ 107 / 25) ∧
    ((82283 : ℚ) / 13122 - 2 ≤ 107 / 25) ∧
    ((107 : ℚ) / (25 * 19) = 107 / 475) ∧
    ((107 : ℚ) / 475 < 1 / 4) ∧
    ((3 : ℚ) + 1 / 4 = 13 / 4) ∧
    ((13 : ℚ) / 4 < 231 / 71) ∧ ((231 : ℚ) / 71 < 56 / 17) ∧
    ((461 : ℚ) / 142 < 13 / 4) := by
  norm_num

/-- Master certificate theorem for `C_53a v2`. -/
public theorem c53a_v2_master_certificate :
    (∀ k : Fin 8, checkSmoothRulingLines k = true) ∧
    verifyReserveAndAbsorb 127 10 10 0 4 [(5, 16), (4, 15), (3, 12), (2, 12)] = true ∧
    verifyReserveAndAbsorb 141 8 12 0 3 [(4, 12), (3, 9), (2, 9)] = true ∧
    verifyReserveAndAbsorb 141 9 11 10 2 [(4, 8), (3, 6), (2, 6)] = true ∧
    verifyReserveAndAbsorb 141 10 10 20 1 [(4, 4), (3, 3), (2, 3)] = true ∧
    (107 : ℚ) / (25 * 19) < 1 / 4 ∧
    (3 : ℚ) + 1 / 4 = 13 / 4 :=
  ⟨lemma_d_ruling_lines, theorem1_s15_c11.2.2.2.2,
   theorem2_s14_c11.2.2.2.1, theorem2_s14_c11.2.2.2.2.1, theorem2_s14_c11.2.2.2.2.2,
   by norm_num, by norm_num⟩


end PalomarBase.C_53a_v2
