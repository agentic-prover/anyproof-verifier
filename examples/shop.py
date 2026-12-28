def average(prices):
    return sum(prices) / len(prices)

def slug(title):
    words = title.lower().split(" ")
    return "-".join(w[0].upper() + w[1:] for w in words)
