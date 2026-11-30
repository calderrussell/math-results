import Std

/-! Direct finite probability certificate for the 67-vertex Paley tournament.
All faces of the dice have equal weight. A label occurs on exactly one face. -/
namespace PaleyDice
abbrev Vertex := Fin 67

def faces : Array (List Nat) := #[
  [33, 100, 167, 234, 301, 368, 435, 502, 569, 636, 703, 804, 805],
  [35, 128, 139, 251, 330, 342, 427, 511, 573, 641, 686, 803, 808],
  [18, 86, 170, 247, 269, 366, 434, 513, 553, 667, 733, 802, 811],
  [24, 90, 192, 231, 316, 401, 415, 536, 542, 617, 691, 800, 812],
  [2, 110, 146, 266, 290, 394, 417, 524, 545, 663, 704, 801, 806],
  [58, 73, 148, 224, 335, 359, 432, 535, 584, 624, 683, 799, 807],
  [11, 112, 137, 254, 308, 384, 406, 516, 592, 629, 709, 798, 815],
  [52, 118, 142, 258, 322, 355, 430, 496, 577, 632, 680, 791, 810],
  [6, 81, 182, 259, 281, 358, 426, 499, 557, 670, 736, 790, 820],
  [50, 102, 195, 208, 306, 360, 444, 485, 541, 640, 732, 789, 821],
  [3, 123, 160, 246, 315, 346, 455, 518, 576, 642, 674, 788, 824],
  [28, 87, 191, 228, 276, 345, 456, 498, 588, 654, 711, 782, 825],
  [29, 121, 144, 242, 288, 343, 453, 521, 563, 631, 727, 779, 828],
  [64, 68, 197, 218, 299, 371, 421, 487, 580, 635, 716, 778, 834],
  [7, 117, 169, 226, 305, 377, 418, 531, 597, 608, 708, 775, 836],
  [61, 72, 171, 236, 284, 385, 409, 494, 574, 665, 712, 774, 837],
  [56, 93, 174, 204, 272, 380, 413, 522, 575, 650, 719, 797, 818],
  [49, 120, 145, 205, 324, 382, 441, 509, 581, 606, 696, 784, 827],
  [46, 85, 153, 232, 332, 367, 446, 532, 572, 620, 671, 787, 823],
  [4, 116, 187, 248, 271, 374, 442, 495, 547, 648, 726, 772, 841],
  [10, 94, 162, 255, 320, 364, 443, 477, 556, 660, 721, 776, 831],
  [34, 122, 149, 223, 270, 395, 411, 481, 595, 668, 713, 770, 838],
  [16, 109, 159, 263, 303, 373, 439, 474, 543, 653, 731, 771, 839],
  [45, 70, 190, 212, 307, 388, 451, 473, 562, 643, 717, 794, 817],
  [5, 104, 172, 262, 310, 370, 452, 476, 598, 619, 695, 768, 843],
  [37, 105, 196, 206, 293, 396, 437, 519, 552, 645, 677, 766, 845],
  [60, 89, 168, 210, 327, 347, 445, 471, 591, 618, 735, 761, 847],
  [30, 91, 157, 267, 282, 348, 469, 490, 594, 609, 718, 760, 854],
  [31, 113, 152, 233, 285, 379, 465, 470, 555, 639, 734, 792, 816],
  [12, 76, 194, 244, 323, 337, 467, 528, 558, 637, 685, 767, 842],
  [19, 103, 151, 219, 331, 381, 433, 501, 600, 604, 714, 759, 852],
  [20, 124, 186, 229, 309, 362, 412, 523, 587, 611, 699, 754, 855],
  [27, 95, 154, 211, 319, 389, 431, 510, 593, 655, 678, 763, 840],
  [9, 127, 156, 213, 283, 378, 404, 534, 570, 658, 729, 765, 844],
  [8, 108, 163, 252, 295, 387, 459, 489, 590, 613, 698, 793, 809],
  [15, 126, 199, 256, 280, 369, 424, 529, 538, 646, 679, 752, 851],
  [65, 69, 177, 260, 328, 350, 457, 503, 548, 612, 692, 786, 814],
  [47, 71, 183, 240, 313, 375, 428, 525, 589, 614, 673, 777, 832],
  [51, 75, 175, 253, 278, 392, 422, 497, 565, 657, 697, 785, 822],
  [26, 107, 173, 257, 317, 338, 447, 480, 583, 607, 723, 758, 850],
  [38, 129, 150, 238, 275, 340, 463, 504, 578, 628, 720, 762, 848],
  [41, 96, 188, 209, 296, 386, 454, 526, 546, 630, 690, 757, 849],
  [66, 97, 158, 214, 274, 402, 423, 517, 559, 661, 684, 751, 859],
  [13, 133, 164, 268, 326, 356, 450, 483, 560, 626, 676, 750, 862],
  [63, 111, 166, 202, 286, 399, 419, 505, 567, 649, 689, 783, 826],
  [23, 125, 140, 225, 289, 365, 468, 482, 550, 651, 737, 749, 858],
  [54, 77, 161, 230, 325, 376, 410, 520, 564, 623, 722, 746, 860],
  [55, 82, 193, 235, 311, 357, 462, 478, 601, 605, 682, 744, 867],
  [36, 84, 198, 220, 312, 353, 448, 500, 537, 666, 702, 781, 830],
  [40, 106, 181, 227, 321, 391, 405, 514, 540, 652, 681, 780, 829],
  [17, 131, 135, 237, 300, 354, 420, 515, 599, 647, 701, 748, 861],
  [32, 98, 180, 245, 304, 398, 403, 533, 554, 622, 687, 796, 819],
  [67, 80, 200, 222, 291, 383, 416, 475, 566, 627, 728, 743, 864],
  [14, 115, 155, 207, 334, 393, 425, 493, 603, 616, 700, 742, 866],
  [53, 78, 179, 250, 294, 339, 449, 508, 539, 659, 710, 756, 857],
  [22, 101, 189, 261, 333, 344, 414, 512, 551, 662, 672, 740, 870],
  [59, 132, 136, 216, 277, 390, 436, 491, 579, 615, 730, 773, 833],
  [44, 99, 165, 264, 287, 336, 466, 486, 582, 621, 706, 755, 856],
  [48, 88, 201, 215, 298, 341, 460, 492, 549, 669, 694, 739, 865],
  [25, 74, 184, 243, 273, 351, 464, 507, 571, 664, 707, 753, 853],
  [43, 79, 143, 203, 302, 400, 461, 484, 596, 625, 725, 769, 835],
  [1, 130, 178, 265, 314, 352, 438, 488, 568, 634, 688, 764, 846],
  [42, 92, 141, 217, 329, 397, 440, 506, 586, 638, 675, 745, 868],
  [57, 119, 185, 221, 297, 363, 429, 479, 544, 644, 724, 795, 813],
  [62, 83, 176, 239, 318, 372, 407, 530, 561, 610, 705, 741, 871],
  [39, 114, 138, 241, 279, 361, 458, 472, 585, 656, 715, 747, 863],
  [21, 134, 147, 249, 292, 349, 408, 527, 602, 633, 693, 738, 869]]

def die (i : Vertex) : List Nat := faces[i.val]!

def winCount (i j : Vertex) : Nat :=
  (die i).foldl (fun total x => total + (die j).countP (· < x)) 0

def squareDifference (i j : Vertex) : Bool :=
  (List.range 67).any fun a => a != 0 && a*a % 67 == (i.val + 67 - j.val) % 67

private theorem faces_size : faces.size = 67 := by decide

private theorem die_eq_getElem (i : Vertex) :
    die i = faces.toList[i.val]'(by simp [faces_size, i.isLt]) := by
  unfold die
  rw [getElem!_pos faces i.val (by simp [faces_size, i.isLt])]
  rfl

private def Stratified (k : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => 67 * k < x ∧ x ≤ 67 * (k + 1) ∧ Stratified (k + 1) xs

private def checkStratified (k : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (67 * k < x) && decide (x ≤ 67 * (k + 1)) && checkStratified (k + 1) xs

private theorem checkStratified_sound {k : Nat} {xs : List Nat}
    (h : checkStratified k xs = true) : Stratified k xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    simp only [checkStratified, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, ih h.2⟩

private theorem all_stratified_bool :
    faces.toList.all (fun d => decide (d.length = 13) && checkStratified 0 d) = true := by
  decide +kernel

private theorem die_mem_faces (i : Vertex) : die i ∈ faces.toList := by
  rw [die_eq_getElem i]
  exact List.getElem_mem _

theorem uniform_size : ∀ i : Vertex, (die i).length = 13 := by
  intro i
  have h := List.all_eq_true.mp all_stratified_bool (die i) (die_mem_faces i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem die_stratified (i : Vertex) : Stratified 0 (die i) := by
  have h := List.all_eq_true.mp all_stratified_bool (die i) (die_mem_faces i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact checkStratified_sound h.2

def label (i : Vertex) (k : Fin 13) : Nat := (die i)[k.val]!

private theorem stratified_getElem {m : Nat} {xs : List Nat} (h : Stratified m xs) :
    ∀ {k : Nat} (hk : k < xs.length),
      67 * (m + k) < xs[k] ∧ xs[k] ≤ 67 * (m + k + 1) := by
  induction xs generalizing m with
  | nil => intro k hk; cases hk
  | cons x xs ih =>
    intro k hk
    cases k with
    | zero =>
      exact ⟨by simpa using h.1, by simpa using h.2.1⟩
    | succ k' =>
      have hrec := ih h.2.2 (Nat.lt_of_succ_lt_succ hk)
      refine ⟨?_, ?_⟩
      · have h1 : m + (k' + 1) = m + 1 + k' := by omega
        rw [h1]; exact hrec.1
      · have h2 : m + (k' + 1) + 1 = m + 1 + k' + 1 := by omega
        rw [h2]; exact hrec.2

private theorem label_bounds (i : Vertex) (k : Fin 13) :
    67 * k.val < label i k ∧ label i k ≤ 67 * (k.val + 1) := by
  have hlt : k.val < (die i).length := by rw [uniform_size i]; exact k.isLt
  have hb := stratified_getElem (die_stratified i) hlt
  unfold label
  rw [getElem!_pos (die i) k.val hlt]
  simpa using hb

-- Each row records which die owns each residue (label - 1) mod 67 in that rank layer.
private def rowOwners : List (List Nat) := [
  [61, 4, 10, 19, 24, 8, 14, 34, 33, 20, 6, 29, 43, 53, 35, 22, 50, 2, 30, 31, 66, 55, 45, 3, 59, 39, 32, 11, 12, 27, 28, 51, 0, 21, 1, 48, 25, 40, 65, 49, 41, 62, 60, 57, 23, 18, 37, 58, 17, 9, 38, 7, 54, 46, 47, 16, 63, 5, 56, 26, 15, 64, 44, 13, 36, 42, 52],
  [13, 36, 23, 37, 15, 5, 59, 38, 29, 46, 54, 60, 52, 8, 47, 64, 48, 18, 2, 11, 58, 26, 3, 27, 62, 16, 20, 32, 41, 42, 51, 57, 0, 55, 9, 30, 24, 25, 49, 39, 34, 22, 4, 44, 6, 28, 65, 53, 19, 14, 7, 63, 17, 12, 21, 10, 31, 45, 35, 33, 1, 40, 61, 50, 56, 43, 66],
  [50, 56, 6, 65, 1, 45, 62, 7, 60, 12, 17, 4, 66, 5, 21, 40, 30, 28, 18, 32, 53, 33, 27, 42, 22, 10, 46, 20, 34, 43, 57, 44, 0, 26, 14, 2, 15, 24, 39, 16, 38, 64, 36, 61, 54, 51, 49, 8, 37, 59, 63, 31, 19, 41, 55, 23, 11, 3, 47, 29, 9, 25, 13, 48, 35, 52, 58],
  [44, 60, 16, 17, 25, 53, 9, 41, 26, 32, 23, 33, 42, 58, 56, 62, 13, 30, 48, 63, 52, 21, 5, 45, 14, 49, 11, 31, 46, 3, 18, 28, 0, 47, 15, 50, 40, 64, 37, 65, 12, 59, 29, 51, 10, 2, 19, 66, 54, 1, 34, 38, 6, 20, 35, 39, 7, 8, 36, 55, 24, 22, 57, 61, 4, 27, 43],
  [2, 21, 19, 16, 59, 42, 40, 11, 56, 38, 65, 35, 8, 27, 33, 15, 28, 44, 57, 12, 45, 4, 52, 66, 25, 54, 34, 41, 63, 58, 13, 50, 0, 60, 22, 51, 14, 9, 23, 6, 31, 24, 47, 48, 37, 61, 10, 3, 39, 64, 32, 20, 49, 7, 29, 17, 46, 43, 26, 36, 62, 1, 30, 18, 55, 53, 5],
  [57, 29, 39, 54, 40, 58, 1, 12, 55, 11, 10, 26, 27, 66, 36, 59, 61, 48, 50, 7, 43, 47, 8, 5, 9, 65, 31, 63, 20, 45, 2, 18, 0, 35, 24, 13, 64, 22, 19, 37, 46, 14, 33, 28, 16, 30, 17, 52, 6, 15, 41, 34, 23, 32, 56, 49, 38, 53, 4, 21, 25, 62, 51, 44, 60, 3, 42],
  [51, 33, 49, 6, 64, 66, 15, 46, 21, 31, 16, 55, 3, 52, 4, 14, 44, 50, 13, 38, 42, 35, 53, 8, 1, 37, 63, 7, 32, 5, 30, 2, 0, 56, 25, 61, 22, 62, 17, 19, 20, 9, 26, 18, 39, 48, 54, 43, 23, 24, 12, 41, 10, 11, 36, 65, 34, 58, 60, 47, 40, 59, 28, 57, 29, 45, 27],
  [28, 26, 65, 23, 22, 52, 24, 20, 47, 63, 39, 21, 45, 43, 60, 9, 57, 13, 61, 34, 27, 56, 58, 53, 15, 19, 7, 38, 11, 8, 48, 30, 0, 36, 40, 44, 62, 59, 54, 17, 32, 1, 55, 2, 49, 50, 6, 42, 10, 25, 46, 12, 16, 31, 4, 37, 41, 66, 29, 35, 64, 14, 18, 51, 33, 5, 3],
  [48, 35, 54, 49, 9, 3, 22, 63, 4, 41, 19, 36, 58, 45, 55, 25, 2, 51, 28, 20, 8, 29, 42, 43, 64, 23, 12, 46, 38, 52, 44, 61, 0, 33, 59, 18, 1, 15, 16, 10, 7, 40, 56, 13, 17, 57, 39, 5, 65, 62, 31, 11, 37, 34, 26, 6, 32, 27, 21, 60, 14, 24, 50, 30, 47, 66, 53],
  [30, 47, 17, 39, 14, 27, 64, 31, 36, 34, 37, 56, 53, 3, 26, 24, 18, 57, 51, 46, 5, 60, 43, 52, 40, 6, 41, 12, 7, 66, 61, 13, 0, 29, 62, 28, 9, 1, 10, 23, 63, 25, 35, 50, 19, 44, 16, 45, 49, 22, 11, 32, 65, 38, 33, 54, 20, 42, 55, 4, 59, 15, 48, 2, 21, 58, 8],
  [18, 55, 37, 10, 62, 43, 25, 32, 35, 7, 49, 47, 5, 42, 29, 1, 51, 61, 44, 41, 3, 36, 66, 58, 24, 17, 38, 34, 31, 53, 50, 48, 0, 4, 64, 57, 59, 14, 6, 54, 11, 15, 21, 30, 65, 13, 23, 27, 16, 40, 20, 46, 39, 63, 60, 19, 12, 52, 33, 56, 22, 9, 2, 28, 26, 8, 45],
  [66, 58, 55, 64, 53, 52, 47, 62, 46, 65, 50, 45, 43, 42, 35, 59, 31, 57, 54, 41, 39, 30, 27, 26, 40, 32, 61, 33, 25, 29, 24, 60, 21, 22, 19, 56, 15, 14, 20, 37, 13, 12, 49, 48, 11, 44, 17, 38, 36, 18, 10, 9, 8, 7, 28, 34, 23, 63, 51, 16, 6, 5, 3, 4, 2, 1, 0],
  [0, 4, 5, 1, 34, 7, 2, 3, 63, 36, 6, 28, 23, 16, 51, 8, 9, 38, 18, 10, 11, 44, 17, 12, 49, 48, 20, 37, 56, 13, 60, 14, 15, 21, 22, 32, 19, 29, 24, 33, 25, 61, 26, 40, 41, 39, 35, 30, 59, 27, 31, 57, 54, 45, 42, 46, 50, 43, 65, 52, 58, 53, 47, 62, 66, 55, 64]
]

private def checkRowOwnersDie (i : Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | x :: xs, row :: rows =>
      (row[(x - 1) % 67]! == i) && checkRowOwnersDie i xs rows
  | _, _ => false

private theorem checkRowOwnersDie_spec {i : Nat} {xs : List Nat} {rows : List (List Nat)}
    (h : checkRowOwnersDie i xs rows = true) :
    ∀ {k : Nat}, k < xs.length → rows[k]![(xs[k]! - 1) % 67]! = i := by
  induction xs generalizing rows with
  | nil => intro k hk; cases hk
  | cons x xs ih =>
    cases rows with
    | nil => simp [checkRowOwnersDie] at h
    | cons row rows =>
      simp only [checkRowOwnersDie, Bool.and_eq_true, beq_iff_eq] at h
      intro k hk
      cases k with
      | zero => exact h.1
      | succ k' => exact ih h.2 (Nat.lt_of_succ_lt_succ hk)

private def checkAllOwners : List (List Nat × Nat) → Bool
  | [] => true
  | (d, i) :: rest => checkRowOwnersDie i d rowOwners && checkAllOwners rest

private theorem checkAllOwners_spec {L : List (List Nat × Nat)} (h : checkAllOwners L = true) :
    ∀ {p : List Nat × Nat}, p ∈ L → checkRowOwnersDie p.2 p.1 rowOwners = true := by
  induction L with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    simp only [checkAllOwners, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 hp

private theorem all_owners_ok : checkAllOwners faces.toList.zipIdx = true := by decide +kernel

private theorem die_zipIdx_mem (i : Vertex) : (die i, i.val) ∈ faces.toList.zipIdx := by
  have hi : i.val < faces.toList.zipIdx.length := by
    simp [faces_size, i.isLt]
  have hmem := List.getElem_mem hi
  have hget : (faces.toList.zipIdx)[i.val]'hi = (die i, i.val) := by
    simp [die_eq_getElem i]
  rwa [hget] at hmem

private theorem owner_of_label (i : Vertex) (k : Fin 13) :
    rowOwners[k.val]![(label i k - 1) % 67]! = i.val := by
  have hrow := checkAllOwners_spec all_owners_ok (die_zipIdx_mem i)
  have hlt : k.val < (die i).length := by rw [uniform_size i]; exact k.isLt
  exact checkRowOwnersDie_spec hrow hlt

theorem all_labels_distinct {i j : Vertex} {k l : Fin 13} (h : label i k = label j l) :
    i = j ∧ k = l := by
  have ha := label_bounds i k
  have hb := label_bounds j l
  have hkl : k = l := Fin.ext (by omega)
  subst hkl
  have hi := owner_of_label i k
  have hj := owner_of_label j k
  rw [h] at hi
  exact ⟨Fin.ext (hi.symm.trans hj), rfl⟩

private def rowWins : List Nat → List Nat → Nat
  | a :: as, b :: bs => (if b < a then 1 else 0) + rowWins as bs
  | _, _ => 0

private def winCountRec : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: xs, ys => ys.countP (· < x) + winCountRec xs ys

private theorem foldl_countP_eq (xs ys : List Nat) (init : Nat) :
    xs.foldl (fun total x => total + ys.countP (· < x)) init = init + winCountRec xs ys := by
  induction xs generalizing init with
  | nil => simp [winCountRec]
  | cons x xs ih =>
    simp only [List.foldl_cons, winCountRec, ih, Nat.add_assoc]

private theorem winCount_eq_rec (i j : Vertex) : winCount i j = winCountRec (die i) (die j) := by
  simpa [winCount] using foldl_countP_eq (die i) (die j) 0

private theorem stratified_all_gt {m x : Nat} {ys : List Nat}
    (hy : Stratified m ys) (hx : x ≤ 67 * m) : ∀ y ∈ ys, x < y := by
  induction ys generalizing m with
  | nil => intro y hy'; cases hy'
  | cons y ys ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have := hy.1; omega
    · exact ih hy.2.2 (by omega) z hz

private theorem countP_lt_eq_zero {x : Nat} {ys : List Nat} (h : ∀ y ∈ ys, x < y) :
    ys.countP (· < x) = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : x < y := h y (List.mem_cons_self)
    have hlt : decide (y < x) = false := decide_eq_false (by omega)
    simp [hlt, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private theorem winCountRec_cons_right {y : Nat} {xs ys : List Nat} (h : ∀ x ∈ xs, y < x) :
    winCountRec xs (y :: ys) = xs.length + winCountRec xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : y < x := h x (List.mem_cons_self)
    have hlt : decide (y < x) = true := decide_eq_true hx
    have hrest := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [winCountRec, List.countP_cons, hlt, ite_true, List.length_cons, hrest]
    omega

private theorem winCountRec_stratified {k : Nat} {xs ys : List Nat}
    (hx : Stratified k xs) (hy : Stratified k ys) (hlen : xs.length = ys.length) :
    winCountRec xs ys = xs.length * (xs.length - 1) / 2 + rowWins xs ys := by
  induction xs generalizing ys k with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      have hgt_y : ∀ y' ∈ ys, x < y' := stratified_all_gt hy.2.2 hx.2.1
      have hgt_x : ∀ x' ∈ xs, y < x' := stratified_all_gt hx.2.2 hy.2.1
      have hzero : ys.countP (· < x) = 0 := countP_lt_eq_zero hgt_y
      have hright : winCountRec xs (y :: ys) = xs.length + winCountRec xs ys :=
        winCountRec_cons_right hgt_x
      have hih := ih hx.2.2 hy.2.2 hlen'
      have htri : xs.length + xs.length * (xs.length - 1) / 2 =
          (xs.length + 1) * xs.length / 2 := by
        cases hm : xs.length with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel]
          have h1 : (m + 1) + (m + 1) * m / 2 = (2 * (m + 1) + (m + 1) * m) / 2 := by omega
          have h2 : 2 * (m + 1) + (m + 1) * m = (m + 1 + 1) * (m + 1) := by
            rw [Nat.mul_comm 2 (m + 1), ← Nat.mul_add, Nat.mul_comm]
            congr 1; omega
          rw [h1, h2]
      by_cases hlt : y < x
      · simp only [winCountRec, List.countP_cons, decide_eq_true hlt, ite_true, hzero, hright,
          hih, rowWins, if_pos hlt, List.length_cons, Nat.add_sub_cancel]
        omega
      · simp only [winCountRec, List.countP_cons, decide_eq_false hlt, Bool.false_eq_true,
          ite_false, hzero, hright, hih, rowWins, if_neg hlt, List.length_cons, Nat.add_sub_cancel]
        omega

private theorem winCount_eq_stratified (i j : Vertex) :
    winCount i j = 78 + rowWins (die i) (die j) := by
  rw [winCount_eq_rec, winCountRec_stratified (die_stratified i) (die_stratified j)
    (by rw [uniform_size i, uniform_size j]), uniform_size i]

private theorem rowWins_add_comm {xs ys : List Nat} (hlen : xs.length = ys.length)
    (hneq : ∀ k : Nat, k < xs.length → xs[k]! ≠ ys[k]!) :
    rowWins xs ys + rowWins ys xs = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have hxy : x ≠ y := hneq 0 (Nat.zero_lt_succ _)
      have hrest := ih (Nat.succ.inj hlen) (fun k hk => hneq (k + 1) (Nat.succ_lt_succ hk))
      simp only [rowWins, List.length_cons]
      by_cases h1 : y < x
      · have h2 : ¬ x < y := by omega
        simp [h1, h2]; omega
      · have h2 : x < y := by omega
        simp [h1, h2]; omega

private theorem rowWins_symm {i j : Vertex} (hij : i ≠ j) :
    rowWins (die i) (die j) + rowWins (die j) (die i) = 13 := by
  have h := rowWins_add_comm (xs := die i) (ys := die j)
    (by rw [uniform_size i, uniform_size j]) (fun k hk => by
    have hk' : k < 13 := by rwa [uniform_size i] at hk
    intro heq
    exact hij (all_labels_distinct (k := ⟨k, hk'⟩) (l := ⟨k, hk'⟩) heq).1)
  rwa [uniform_size i] at h

private def qrMask : Nat := 61808106872519771730

private def qrFast (d : Nat) : Bool := (qrMask / 2 ^ d) % 2 == 1

private def isQR (d : Fin 67) : Bool :=
  (List.range 67).any fun a => a != 0 && a * a % 67 == d.val

private theorem isQR_eq_qrFast : ∀ d : Fin 67, isQR d = qrFast d.val := by decide +kernel

private theorem qrFast_antisymm :
    ∀ d : Fin 67, d.val ≠ 0 → qrFast (67 - d.val) = !qrFast d.val := by decide +kernel

private theorem squareDifference_eq_qrFast (i j : Vertex) :
    squareDifference i j = qrFast ((i.val + 67 - j.val) % 67) := by
  let d : Fin 67 := ⟨(i.val + 67 - j.val) % 67, Nat.mod_lt _ (by decide)⟩
  change isQR d = qrFast d.val
  exact isQR_eq_qrFast d

private theorem squareDifference_antisymm {i j : Vertex} (hij : i ≠ j) :
    squareDifference j i = !squareDifference i j := by
  rw [squareDifference_eq_qrFast j i, squareDifference_eq_qrFast i j]
  let d : Fin 67 := ⟨(i.val + 67 - j.val) % 67, Nat.mod_lt _ (by decide)⟩
  have hd0 : d.val ≠ 0 := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp [d]; omega
  have hcomp : (j.val + 67 - i.val) % 67 = 67 - d.val := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp [d]; omega
  rw [hcomp]
  exact qrFast_antisymm d hd0

private def checkAgainst (i : Nat) (di : List Nat) : List (List Nat × Nat) → Bool
  | [] => true
  | (dj, j) :: rest =>
      (decide (7 ≤ rowWins di dj) == qrFast ((i + 67 - j) % 67)) &&
      checkAgainst i di rest

private def checkAllPairs : List (List Nat × Nat) → Bool
  | [] => true
  | (di, i) :: rest => checkAgainst i di rest && checkAllPairs rest

private theorem checkAgainst_spec {i : Nat} {di : List Nat} {L : List (List Nat × Nat)}
    (h : checkAgainst i di L = true) {dj : List Nat} {j : Nat} (hmem : (dj, j) ∈ L) :
    decide (7 ≤ rowWins di dj) = qrFast ((i + 67 - j) % 67) := by
  induction L with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨dk, k⟩
    simp only [checkAgainst, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hmem with heq | hmem
    · cases heq; exact h.1
    · exact ih h.2 hmem

private theorem checkAllPairs_spec {L : List (List Nat × Nat)} (h : checkAllPairs L = true) :
    ∀ {p q : Nat} (hp : p < L.length) (hq : q < L.length), p < q →
      decide (7 ≤ rowWins L[p].1 L[q].1) = qrFast ((L[p].2 + 67 - L[q].2) % 67) := by
  induction L with
  | nil => intro p _ hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨di, i⟩
    simp only [checkAllPairs, Bool.and_eq_true] at h
    intro p q hp hq hpq
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        have hq' : q' < tl.length := Nat.lt_of_succ_lt_succ hq
        exact checkAgainst_spec h.1 (List.getElem_mem hq')
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        exact ih h.2 (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq) (Nat.lt_of_succ_lt_succ hpq)

private theorem all_pairs_ok : checkAllPairs faces.toList.zipIdx = true := by decide +kernel

private theorem realizes_lt {i j : Vertex} (hlt : i.val < j.val) :
    7 ≤ rowWins (die i) (die j) ↔ squareDifference i j = true := by
  have hi : i.val < faces.toList.zipIdx.length := by simp [faces_size, i.isLt]
  have hj : j.val < faces.toList.zipIdx.length := by simp [faces_size, j.isLt]
  have h := checkAllPairs_spec all_pairs_ok hi hj hlt
  simp only [List.getElem_zipIdx, Nat.zero_add] at h
  rw [← die_eq_getElem i, ← die_eq_getElem j, ← squareDifference_eq_qrFast i j] at h
  rw [← h, decide_eq_true_eq]

theorem realizes_paley : ∀ i j : Vertex, i ≠ j →
    (169 < 2 * winCount i j ↔ squareDifference i j = true) := by
  intro i j hij
  rw [winCount_eq_stratified i j]
  have h169 : 169 < 2 * (78 + rowWins (die i) (die j)) ↔ 7 ≤ rowWins (die i) (die j) := by
    omega
  rw [h169]
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · exact realizes_lt hlt
  · have hji := realizes_lt hgt
    have hsum := rowWins_symm hij
    have hanti := squareDifference_antisymm hij.symm
    cases hsq : squareDifference j i
    · rw [hsq] at hji hanti
      simp only [Bool.false_eq_true, iff_false, Nat.not_le] at hji
      simp only [Bool.not_false] at hanti
      rw [hanti]
      exact ⟨fun _ => rfl, fun _ => by omega⟩
    · rw [hsq] at hji hanti
      simp only [iff_true] at hji
      simp only [Bool.not_true] at hanti
      rw [hanti]
      exact ⟨fun h => absurd (by omega : False) False.elim, fun h => by cases h⟩

#print axioms uniform_size
#print axioms all_labels_distinct
#print axioms realizes_paley
end PaleyDice
