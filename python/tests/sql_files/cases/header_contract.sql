-- contract: amount >= 0
-- ensures: unique(id)
/* A paid order is one over ten. */
SELECT id, amount -- the amount in cents
FROM orders
WHERE amount > 10
