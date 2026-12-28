"""Game and grade scoring."""

BONUS_PER_STREAK = 10
MAX_BONUS = 50


# requires: 0 <= score and score <= 100
# ensures: implies(score >= 90, result == "A")
# ensures: implies(score >= 80 and score < 90, result == "B")
# ensures: implies(score >= 70 and score < 80, result == "C")
# ensures: implies(score >= 60 and score < 70, result == "D")
# ensures: implies(score < 60, result == "F")
def letter_grade(score: int) -> str:
    if score >= 90:
        return "A"
    if score >= 80:
        return "B"
    if score >= 70:
        return "C"
    if score >= 60:
        return "D"
    return "F"


# requires: forall(i, 0, len(weights), weights[i] > 0)
# ensures: implies(len(scores) == 1, result == scores[0])
# ensures: implies(forall(i, 0, len(scores), scores[i] >= 0), result >= 0)
# raises ValueError: len(scores) != len(weights) or len(scores) == 0
def weighted_average(scores: list[int], weights: list[int]) -> int:
    if len(scores) != len(weights) or len(scores) == 0:
        raise ValueError("scores and weights must be non-empty and the same length")
    weighted_sum = 0
    weight_total = 0
    for i in range(len(scores)):
        weighted_sum += scores[i] * weights[i]
        weight_total += weights[i]
    return weighted_sum // weight_total


# requires: streak >= 0
# ensures: result >= base
# ensures: result <= base + MAX_BONUS
# ensures: implies(streak * BONUS_PER_STREAK <= MAX_BONUS, result == base + streak * BONUS_PER_STREAK)
def capped_bonus(base: int, streak: int) -> int:
    bonus = streak * BONUS_PER_STREAK
    if bonus > MAX_BONUS:
        bonus = MAX_BONUS
    return base + bonus


# ensures: 1 <= result and result <= len(all_scores) + 1
# ensures: implies(forall(i, 0, len(all_scores), all_scores[i] <= score), result == 1)
def rank_of(score: int, all_scores: list[int]) -> int:
    # rank 1 is best; ties share the same rank
    better = 0
    for other in all_scores:
        if other > score:
            better += 1
    return better + 1


# requires: base >= 0
# requires: streak >= 0
# requires: penalty >= 0
# ensures: 0 <= result and result <= base + MAX_BONUS
# ensures: implies(penalty == 0, result >= base)
def final_score(base: int, streak: int, penalty: int) -> int:
    score = capped_bonus(base, streak) - penalty
    if score < 0:
        return 0
    return score
