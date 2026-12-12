import Target

private inductive VegaPart where
  | border : VegaColor → VegaPart
  | cycleX : VegaColor → VegaPart
  | cycleY : VegaColor → VegaPart
  | apexX | apexY
  deriving DecidableEq

private def vegaPart {i : ℕ} : VegaVertex i → VegaPart
  | .red _ => .border .red
  | .blue _ => .border .blue
  | .green _ => .border .green
  | .cycleX c => .cycleX c
  | .cycleY c => .cycleY c
  | .apexX => .apexX
  | .apexY => .apexY

private noncomputable def partSize {n i : ℕ} (f : Fin n → VegaVertex i) (p : VegaPart) : ℕ :=
  {u | vegaPart (f u) = p}.ncard

private theorem part_count {n i : ℕ} (f : Fin n → VegaVertex i)
    (parts : List VegaPart) (distinct : parts.Nodup) :
    {u | vegaPart (f u) ∈ parts}.ncard = (parts.map (partSize f)).sum := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    obtain ⟨fresh, distinctTail⟩ := List.nodup_cons.mp distinct
    have split : {u | vegaPart (f u) ∈ part :: rest} =
        {u | vegaPart (f u) = part} ∪ {u | vegaPart (f u) ∈ rest} := by
      ext u
      simp
    have disjoint : Disjoint {u | vegaPart (f u) = part} {u | vegaPart (f u) ∈ rest} := by
      refine Set.disjoint_left.mpr ?_
      intro u hu htail
      exact fresh ((show vegaPart (f u) = part from hu) ▸ htail)
    rw [split, Set.ncard_union_eq disjoint, ih distinctTail]
    rfl

private theorem part_border {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.border c) = VegaBorderSize f c := by
  unfold partSize VegaBorderSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart, VegaBorderColor]

private theorem part_cycleX {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.cycleX c) = VegaClassSize f (.cycleX c) := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

private theorem part_cycleY {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.cycleY c) = VegaClassSize f (.cycleY c) := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

private theorem other_colors {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : VegaColor) :
    x ≠ a ↔ x = b ∨ x = c := by
  cases a <;> cases b <;> cases c <;> cases x <;> simp_all

private theorem all_parts {n i : ℕ} (f : Fin n → VegaVertex i) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n = partSize f (.border a) + partSize f (.border b) + partSize f (.border c) +
      partSize f (.cycleX a) + partSize f (.cycleX b) + partSize f (.cycleX c) +
      partSize f (.cycleY a) + partSize f (.cycleY b) + partSize f (.cycleY c) +
      partSize f .apexX + partSize f .apexY := by
  let parts : List VegaPart := [.border a, .border b, .border c,
    .cycleX a, .cycleX b, .cycleX c, .cycleY a, .cycleY b, .cycleY c, .apexX, .apexY]
  have distinct : parts.Nodup := by
    cases a <;> cases b <;> cases c <;> first | contradiction | decide
  have complete : {u | vegaPart (f u) ∈ parts} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    change vegaPart (f u) ∈ parts
    have color_mem (d : VegaColor) : d = a ∨ d = b ∨ d = c := by
      by_cases hd : d = a
      · exact Or.inl hd
      · exact Or.inr ((other_colors hab hac hbc d).mp hd)
    cases f u <;> simp [parts, vegaPart, color_mem]
  have counted := part_count f parts distinct
  rw [complete, Set.ncard_univ, Nat.card_fin] at counted
  simpa [parts, Nat.add_assoc] using counted

private theorem degree_count {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (v : VegaVertex i) (parts : List VegaPart) (distinct : parts.Nodup)
    (correct : ∀ u, VegaAdj dY dR v (f u) ↔ vegaPart (f u) ∈ parts) :
    VegaDegree dY dR f v = (parts.map (partSize f)).sum := by
  unfold VegaDegree
  rw [← part_count f parts distinct]
  congr 1
  exact Set.ext correct

private theorem cycleX_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleX a) =
      partSize f (.border a) + partSize f (.cycleY b) + partSize f (.cycleY c) + partSize f .apexX := by
  have others (d : VegaColor) : ¬ a = d ↔ b = d ∨ c = d := by
    simpa only [eq_comm, ne_comm] using other_colors hab hac hbc d
  have pattern := degree_count (.cycleX a) [.border a, .cycleY b, .cycleY c, .apexX]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart, eq_comm])
  simpa [Nat.add_assoc] using pattern

private theorem cycleY_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleY a) =
      partSize f (.border a) + partSize f (.cycleX b) + partSize f (.cycleX c) + partSize f .apexY := by
  have pattern := degree_count (.cycleY a) [.border a, .cycleX b, .cycleX c, .apexY]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart,
        other_colors hab hac hbc, Ne.symm, eq_comm])
  simpa [Nat.add_assoc] using pattern

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f blowup t j k htj htk hjk
  have dxJ := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htj.symm hjk htk)
  have dxK := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htk.symm hjk.symm htj)
  have dyJ := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htj.symm hjk htk)
  have dyK := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htk.symm hjk.symm htj)
  have total := congrArg (fun z : ℕ => (z : ℚ)) (all_parts f htj htk hjk)
  push_cast at dxJ dxK dyJ dyK total
  dsimp [VegaSlack]
  simp only [← part_cycleX, ← part_cycleY, ← part_border]
  constructor
  · linarith only [dxK, dyJ, total]
  · linarith only [dxJ, dyK, total]
